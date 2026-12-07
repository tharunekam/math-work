module

prelude
public import CoreSmallObstruction
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open Nat

/-- Every prescribed family of nontrivial divisors misses one genuine positive odd residual. -/
def Avoids (m n : Nat) : Prop :=
  ∀ d : Fin m → Nat, (∀ j, 1 < d j) →
    ∃ h, Eligible h ∧ 3 ≤ n-h ∧ (n-h)%2=1 ∧ ∀ j, ¬d j ∣ n-h

theorem avoids_of_coprime {k m limit n : Nat} (less : m<k) (witness : CandidateConclusion k limit n) :
    Avoids m n := by
  obtain ⟨w,entries,pairs⟩ := witness
  intro d large
  apply Classical.byContradiction
  intro failure
  have blocked (i : Fin k) : ∃ j, d j ∣ n-w i := by
    apply Classical.byContradiction
    intro none
    exact failure ⟨w i,(entries i).1,(entries i).2.2.1,(entries i).2.2.2,
      fun j hj => none ⟨j,hj⟩⟩
  let color (i : Fin k) := Classical.choose (blocked i)
  have factor (i : Fin k) : d (color i) ∣ n - w i := Classical.choose_spec (blocked i)
  have injective (i j : Fin k) (e : color i=color j) : i=j := by
    apply Classical.byContradiction
    intro different
    have valNe : i.val≠j.val := fun eq => different (Fin.eq_of_val_eq eq)
    have c : Coprime (n-w i) (n-w j) := by
      rcases Classical.em (i.val<j.val) with lt|lt
      · exact (pairs i j lt).2
      · exact (pairs j i (show j.val<i.val by omega)).2.symm
    have f := factor j
    rw [←e] at f
    have divisor := Nat.dvd_gcd (factor i) f
    rw [c.gcd_eq_one] at divisor
    have one := Nat.eq_one_of_dvd_one divisor
    have big := large (color i)
    omega
  have bound := fin_width color injective
  omega

theorem not_avoids_of_finite_cover {n m : Nat} (small : n≤91)
    (d : Fin m → Nat) (cover : CoversAt n m d) : ¬Avoids m n := by
  intro some
  let safe (i : Fin m) := if 1<d i then d i else 2
  have nontrivial (i : Fin m) : 1<safe i := by
    rcases Classical.em (1<d i) with e|e
    · simpa only [safe,if_pos e] using e
    · simp only [safe,if_neg e]
      decide
  obtain ⟨h,eligible,positive,odd,free⟩ := some safe nontrivial
  obtain ⟨i,large,factor⟩ := finite_cover_has_factor small d cover eligible positive odd
  exact free i (by simpa only [safe,if_pos large] using factor)

#print axioms avoids_of_coprime
#print axioms not_avoids_of_finite_cover
end A154258.ResidueCertificate.Core
