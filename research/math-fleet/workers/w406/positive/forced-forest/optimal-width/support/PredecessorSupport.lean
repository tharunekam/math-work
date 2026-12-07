import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Basic

/-! TheBarLab's finite-43 recurrence inserts a new largest prime and removes
the support factors used to form its successor. These factors and its entire
preceding support can be recovered from the child alone. W43 and W36 found
the historical trace and W114 provided the original price and edge records. -/
open Finset

namespace MathFleet.W406.PredecessorSupport

/-- The prime-support coordinates of one registered edge, after simplifying
the candidate equation to an equality for the successor prime plus one. -/
structure Edge (X : Finset ℕ) (p : ℕ) (Y : Finset ℕ) : Prop where
  factors : ∀ r ∈ X, Nat.Prime r ∧ 3 < r
  rises : ∀ r ∈ X, r < p
  representation : ∃ (k j : ℕ) (U : Finset ℕ), U ⊆ X ∧
    2^k * 3^j * (∏ r ∈ U, r) = p+1 ∧ Y = insert p (X \ U)

def removed (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (fun r => 3 < r)

def predecessor (Y : Finset ℕ) (p : ℕ) : Finset ℕ := Y.erase p ∪ removed p

/-- Simplifying natural subtraction in the registered candidate is justified
by the strict lower edge guard, which makes the successor positive. -/
theorem of_registered {b p k j : ℕ} {X U : Finset ℕ}
    (factors : ∀ r ∈ X, Nat.Prime r ∧ 3 < r) (bounded : ∀ r ∈ X, r ≤ b)
    (sub : U ∈ X.powerset) (above : b < p)
    (candidate : 2^k * 3^j * (∏ r ∈ U, r) - 1 = p) :
    Edge X p (insert p (X \ U)) := by
  refine ⟨factors, fun r hr => lt_of_le_of_lt (bounded r hr) above, ?_⟩
  exact ⟨k, j, U, Finset.mem_powerset.mp sub, by omega, rfl⟩

theorem removed_eq {p k j : ℕ} {U : Finset ℕ}
    (factors : ∀ r ∈ U, Nat.Prime r ∧ 3 < r)
    (value : 2^k * 3^j * (∏ r ∈ U, r) = p+1) : removed p = U := by
  ext r
  unfold removed
  rw [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (by omega : p+1 ≠ 0)]
  constructor
  · rintro ⟨⟨hr, hd⟩, large⟩
    rw [← value] at hd
    rcases hr.dvd_mul.mp hd with powers | factorsDiv
    · rcases hr.dvd_mul.mp powers with two | three
      · have h := Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow two)
        omega
      · have h := Nat.le_of_dvd (by decide : 0 < 3) (hr.dvd_of_dvd_pow three)
        omega
    · obtain ⟨a, ha, divisor⟩ :=
        (hr.prime.dvd_finsetProd_iff (S := U) (fun n : ℕ => n)).mp factorsDiv
      have eq : r = a := (Nat.prime_dvd_prime_iff_eq hr (factors a ha).1).mp divisor
      exact eq.symm ▸ ha
  · intro hr
    refine ⟨⟨(factors r hr).1, ?_⟩, (factors r hr).2⟩
    rw [← value]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun n : ℕ => n) hr) _

theorem Edge.maximum {X Y : Finset ℕ} {p : ℕ} (e : Edge X p Y) :
    p ∈ Y ∧ ∀ r ∈ Y, r ≤ p := by
  obtain ⟨k, j, U, sub, value, rfl⟩ := e.representation
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | h
  · exact le_rfl
  · exact (e.rises r (Finset.mem_sdiff.mp h).1).le

theorem Edge.recover {X Y : Finset ℕ} {p : ℕ} (e : Edge X p Y) :
    predecessor Y p = X := by
  obtain ⟨k, j, U, sub, value, child⟩ := e.representation
  have rem : removed p = U := removed_eq (fun r hr => e.factors r (sub hr)) value
  have fresh : p ∉ X := fun hp => (Nat.lt_irrefl p) (e.rises p hp)
  have freshDiff : p ∉ X \ U := fun h => fresh (Finset.mem_sdiff.mp h).1
  unfold predecessor
  rw [child, Finset.erase_insert freshDiff, rem]
  exact Finset.sdiff_union_of_subset sub

theorem Edge.unique {X X' Y : Finset ℕ} {p p' : ℕ}
    (left : Edge X p Y) (right : Edge X' p' Y) : p = p' ∧ X = X' := by
  have eq : p = p' := le_antisymm (right.maximum.2 p left.maximum.1)
    (left.maximum.2 p' right.maximum.1)
  subst p'
  exact ⟨rfl, left.recover.symm.trans right.recover⟩

/-- The list records edge primes in reverse chronological order. Several
different choices of prices can certify the same list of transitions. -/
inductive History (R : Finset ℕ) : Finset ℕ → List ℕ → Prop
  | root : History R R []
  | step {X Y : Finset ℕ} {p : ℕ} {ps : List ℕ} :
      History R X ps → Edge X p Y → History R Y (p :: ps)

theorem History.above {R X : Finset ℕ} {ps : List ℕ} {r : ℕ}
    (h : History R X ps) (hr : r ∈ R) : ∃ s ∈ X, r ≤ s := by
  induction h with
  | root => exact ⟨r, hr, le_rfl⟩
  | step prev edge ih =>
    obtain ⟨s, hs, lower⟩ := ih
    exact ⟨_, edge.maximum.1, lower.trans (edge.rises s hs).le⟩

theorem no_return {R X : Finset ℕ} {ps : List ℕ} {p m : ℕ}
    (anchor : m ∈ R) (top : ∀ s ∈ R, s ≤ m)
    (prefix : History R X ps) (last : Edge X p R) : False := by
  obtain ⟨s,hs,lower⟩ := prefix.above anchor
  exact (Nat.not_lt_of_ge (top p last.maximum.1)) (lt_of_le_of_lt lower (last.rises s hs))

/-- A fixed support determines the entire sequence of inserted primes
starting from a fixed nonempty root. This holds for every price policy. -/
theorem history_unique {R Y : Finset ℕ} {ps qs : List ℕ} {m : ℕ}
    (anchor : m ∈ R) (top : ∀ s ∈ R, s ≤ m) (left : History R Y ps)
    (right : History R Y qs) : ps = qs := by
  induction left generalizing qs with
  | root =>
    cases right with
    | root => rfl
    | step prev edge => exact (no_return anchor top prev edge).elim
  | step prev edge ih =>
    cases right with
    | root => exact (no_return anchor top prev edge).elim
    | step other edge' =>
      obtain ⟨rfl, rfl⟩ := edge.unique edge'
      exact congrArg (List.cons _) (ih other)

theorem finite43_history_unique {Y : Finset ℕ} {ps qs : List ℕ}
    (left : History {13,19,31,43} Y ps) (right : History {13,19,31,43} Y qs) :
    ps = qs := by
  apply history_unique (m := 43) (by decide : 43 ∈ ({13,19,31,43} : Finset ℕ)) _ left right
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  omega

#print axioms of_registered
#print axioms removed_eq
#print axioms Edge.recover
#print axioms history_unique
#print axioms finite43_history_unique

end MathFleet.W406.PredecessorSupport
