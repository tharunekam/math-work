import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace UnitaryPerfectResearch

/-- An odd prime cannot divide the successor of a no-larger odd natural. -/
theorem odd_prime_not_dvd_successor_of_le {r q : ℕ}
    (hr : r.Prime) (hro : Odd r) (hqo : Odd q) (hqr : q ≤ r) :
    ¬ r ∣ q + 1 := by
  intro hd
  have hr2 := hr.two_le
  have heq : q + 1 = r :=
    Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero q) hd (by omega)
  obtain ⟨i, hi⟩ := hro
  obtain ⟨j, hj⟩ := hqo
  omega

/-- In equal abundance products, a prime maximal in both sets belongs to both sets. -/
theorem maximal_prime_mem_of_abundance_eq {s t : Finset ℕ} {r : ℕ}
    (hrs : r ∈ s)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≤ r)
    (ht : ∀ p ∈ t, p.Prime ∧ Odd p ∧ p ≤ r)
    (heq : (∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p) =
      (∏ p ∈ t, (p + 1)) * (∏ p ∈ s, p)) :
    r ∈ t := by
  have hr := (hs r hrs).1
  have hro := (hs r hrs).2.1
  have hrd : r ∣ ∏ p ∈ s, p := Finset.dvd_prod_of_mem (fun p : ℕ => p) hrs
  have hleft : r ∣ (∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p) := by
    rw [heq]
    exact dvd_mul_of_dvd_right hrd _
  have hnot : ¬ r ∣ ∏ p ∈ s, (p + 1) := by
    apply hr.prime.not_dvd_finsetProd
    intro p hp
    exact odd_prime_not_dvd_successor_of_le hr hro (hs p hp).2.1 (hs p hp).2.2
  have hdt : r ∣ ∏ p ∈ t, p := (hr.dvd_mul.mp hleft).resolve_left hnot
  obtain ⟨p, hpt, hrp⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hdt
  have he : r = p := (Nat.prime_dvd_prime_iff_eq hr (ht p hpt).1).mp hrp
  simpa only [he] using hpt

/-- Removing the same positive element preserves equality of abundance products. -/
theorem erase_preserves_abundance_eq {s t : Finset ℕ} {r : ℕ}
    (hr : 0 < r) (hrs : r ∈ s) (hrt : r ∈ t)
    (heq : (∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p) =
      (∏ p ∈ t, (p + 1)) * (∏ p ∈ s, p)) :
    (∏ p ∈ s.erase r, (p + 1)) * (∏ p ∈ t.erase r, p) =
      (∏ p ∈ t.erase r, (p + 1)) * (∏ p ∈ s.erase r, p) := by
  rw [← Finset.insert_erase hrs, ← Finset.insert_erase hrt] at heq
  simp only [Finset.prod_insert (Finset.notMem_erase r s),
    Finset.prod_insert (Finset.notMem_erase r t)] at heq
  apply mul_left_cancel₀ (a := (r + 1) * r) (by positivity)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using heq

/-- Equality of abundance products determines finite odd-prime sets under a common upper bound. -/
theorem odd_prime_sets_eq_of_abundance_eq_of_bound (N : ℕ) :
    ∀ s t : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≤ N) →
      (∀ p ∈ t, p.Prime ∧ Odd p ∧ p ≤ N) →
      (∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p) =
        (∏ p ∈ t, (p + 1)) * (∏ p ∈ s, p) → s = t := by
  induction N with
  | zero =>
      intro s t hs ht heq
      have hs0 : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hp0 := (hs p hp).1.pos
        have hpbound := (hs p hp).2.2
        omega
      have ht0 : t = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hp0 := (ht p hp).1.pos
        have hpbound := (ht p hp).2.2
        omega
      rw [hs0, ht0]
  | succ N ih =>
      intro s t hs ht heq
      by_cases hrs : N + 1 ∈ s
      · have hrt := maximal_prime_mem_of_abundance_eq hrs hs ht heq
        have heqer := erase_preserves_abundance_eq (hs (N + 1) hrs).1.pos hrs hrt heq
        have hse : ∀ p ∈ s.erase (N + 1), p.Prime ∧ Odd p ∧ p ≤ N := by
          intro p hp
          obtain ⟨hne, hps⟩ := Finset.mem_erase.mp hp
          obtain ⟨hpp, hpo, hpb⟩ := hs p hps
          exact ⟨hpp, hpo, by omega⟩
        have hte : ∀ p ∈ t.erase (N + 1), p.Prime ∧ Odd p ∧ p ≤ N := by
          intro p hp
          obtain ⟨hne, hpt⟩ := Finset.mem_erase.mp hp
          obtain ⟨hpp, hpo, hpb⟩ := ht p hpt
          exact ⟨hpp, hpo, by omega⟩
        have herase := ih (s.erase (N + 1)) (t.erase (N + 1)) hse hte heqer
        simpa only [Finset.insert_erase hrs, Finset.insert_erase hrt] using
          congrArg (fun u : Finset ℕ => insert (N + 1) u) herase
      · by_cases hrt : N + 1 ∈ t
        · exact False.elim (hrs (maximal_prime_mem_of_abundance_eq hrt ht hs heq.symm))
        · apply ih s t ?_ ?_ heq
          · intro p hp
            obtain ⟨hpp, hpo, hpb⟩ := hs p hp
            have hne : p ≠ N + 1 := fun h => hrs (h ▸ hp)
            exact ⟨hpp, hpo, by omega⟩
          · intro p hp
            obtain ⟨hpp, hpo, hpb⟩ := ht p hp
            have hne : p ≠ N + 1 := fun h => hrt (h ▸ hp)
            exact ⟨hpp, hpo, by omega⟩

/-- The abundance ratio is injective on finite sets of odd primes. -/
theorem odd_prime_sets_eq_of_abundance_eq (s t : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    (ht : ∀ p ∈ t, p.Prime ∧ Odd p)
    (heq : (∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p) =
      (∏ p ∈ t, (p + 1)) * (∏ p ∈ s, p)) : s = t := by
  apply odd_prime_sets_eq_of_abundance_eq_of_bound ((s ∪ t).sup id) s t ?_ ?_ heq
  · intro p hp
    exact ⟨(hs p hp).1, (hs p hp).2,
      Finset.le_sup (f := id) (Finset.mem_union.mpr (Or.inl hp))⟩
  · intro p hp
    exact ⟨(ht p hp).1, (ht p hp).2,
      Finset.le_sup (f := id) (Finset.mem_union.mpr (Or.inr hp))⟩

/-- A fixed rational abundance has at most one representing finite set of odd primes. -/
theorem odd_prime_abundance_solutions_subsingleton (A B : ℕ) (hA : 0 < A) :
    {s : Finset ℕ | (∀ p ∈ s, p.Prime ∧ Odd p) ∧
      A * (∏ p ∈ s, (p + 1)) = B * (∏ p ∈ s, p)}.Subsingleton := by
  intro s hs t ht
  apply odd_prime_sets_eq_of_abundance_eq s t hs.1 ht.1
  apply mul_left_cancel₀ (a := A) (Nat.ne_of_gt hA)
  calc
    A * ((∏ p ∈ s, (p + 1)) * (∏ p ∈ t, p)) =
        (A * (∏ p ∈ s, (p + 1))) * (∏ p ∈ t, p) := by ring
    _ = (B * (∏ p ∈ s, p)) * (∏ p ∈ t, p) := by rw [hs.2]
    _ = (B * (∏ p ∈ t, p)) * (∏ p ∈ s, p) := by ring
    _ = (A * (∏ p ∈ t, (p + 1))) * (∏ p ∈ s, p) := by rw [ht.2]
    _ = A * ((∏ p ∈ t, (p + 1)) * (∏ p ∈ s, p)) := by ring

/-- In particular, a fixed rational abundance has finitely many odd-prime-set representations. -/
theorem finite_odd_prime_abundance_solutions (A B : ℕ) (hA : 0 < A) :
    {s : Finset ℕ | (∀ p ∈ s, p.Prime ∧ Odd p) ∧
      A * (∏ p ∈ s, (p + 1)) = B * (∏ p ∈ s, p)}.Finite :=
  (odd_prime_abundance_solutions_subsingleton A B hA).finite

#print axioms odd_prime_not_dvd_successor_of_le
#print axioms maximal_prime_mem_of_abundance_eq
#print axioms erase_preserves_abundance_eq
#print axioms odd_prime_sets_eq_of_abundance_eq_of_bound
#print axioms odd_prime_sets_eq_of_abundance_eq
#print axioms odd_prime_abundance_solutions_subsingleton
#print axioms finite_odd_prime_abundance_solutions

end UnitaryPerfectResearch

