module
public import UniformBudget
import Range196444To51286928
import Range51286930To64809316
import Range64809318To74299168
import Range74299170To86324221
import Range86324223To94478603
import Range94478605To100000000
import Point51286929
import Point64809317
import Point74299169
import Point86324222
import Point94478604

public section
namespace A154258.SegmentedPrimeCover

private theorem fromPoint {n b : Nat} : A154258.ExactOffset.Budget n b ↔ OriginalBounded b n := by
  simp only [A154258.ExactOffset.Budget, A154258.ExactOffset.cost, OriginalBounded, Nat.add_assoc]

private theorem bounded_mono {n a b : Nat} (limit : a ≤ b) (h : OriginalBounded a n) :
    OriginalBounded b n := by
  obtain ⟨p,s,t,hp,ho,hs,ht,hf,hw,he⟩ := h
  exact ⟨p,s,t,hp,ho,hs,ht,hf,hw.trans limit,he⟩

/-- Outside these five inputs the old budget continues to cover the complete prefix. -/
theorem ordinary_cap_100000000 {n : Nat} (first : 5 ≤ n) (last : n ≤ 100000000)
    (ne51286929 : n ≠ 51286929)
    (ne64809317 : n ≠ 64809317)
    (ne74299169 : n ≠ 74299169)
    (ne86324222 : n ≠ 86324222)
    (ne94478604 : n ≠ 94478604) :
    OriginalBounded 196443 n := by
  by_cases small : n ≤ 196443
  · exact bounded_of_smaller n first small
  by_cases upto51286928 : n ≤ 51286928
  · exact original_of_certified (range_196444_51286928 n (by omega) upto51286928)
  by_cases upto64809316 : n ≤ 64809316
  · exact original_of_certified (range_51286930_64809316 n (by omega) upto64809316)
  by_cases upto74299168 : n ≤ 74299168
  · exact original_of_certified (range_64809318_74299168 n (by omega) upto74299168)
  by_cases upto86324221 : n ≤ 86324221
  · exact original_of_certified (range_74299170_86324221 n (by omega) upto86324221)
  by_cases upto94478603 : n ≤ 94478603
  · exact original_of_certified (range_86324223_94478603 n (by omega) upto94478603)
  exact original_of_certified (range_94478605_100000000 n (by omega) last)

/-- Computationally found exceptions, checked in the original Nat.Prime and Nat.fib statement. -/
theorem old_budget_fails_iff_100000000 {n : Nat} (first : 5 ≤ n) (last : n ≤ 100000000) :
    ¬ OriginalBounded 196443 n ↔ n = 51286929 ∨ n = 64809317 ∨ n = 74299169 ∨ n = 86324222 ∨ n = 94478604 := by
  constructor
  · intro h
    by_contra no
    apply h
    exact ordinary_cap_100000000 first last (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro hit ok
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · have h := (A154258.OriginalPoint51286929.exact_budget 196443).mp (fromPoint.mpr ok)
      omega
    · have h := (A154258.OriginalPoint64809317.exact_budget 196443).mp (fromPoint.mpr ok)
      omega
    · have h := (A154258.OriginalPoint74299169.exact_budget 196443).mp (fromPoint.mpr ok)
      omega
    · have h := (A154258.OriginalPoint86324222.exact_budget 196443).mp (fromPoint.mpr ok)
      omega
    · have h := (A154258.OriginalPoint94478604.exact_budget 196443).mp (fromPoint.mpr ok)
      omega

theorem uniform_100000000 (cap : Nat) : UniformBudget cap 100000000 ↔ 976753 ≤ cap := by
  constructor
  · intro h
    exact (A154258.OriginalPoint94478604.exact_budget cap).mp
      (fromPoint.mpr (h 94478604 (by decide) (by decide)))
  · intro hc n first last
    by_cases eq51286929 : n = 51286929
    · subst n
      exact fromPoint.mp ((A154258.OriginalPoint51286929.exact_budget cap).mpr (by omega))
    by_cases eq64809317 : n = 64809317
    · subst n
      exact fromPoint.mp ((A154258.OriginalPoint64809317.exact_budget cap).mpr (by omega))
    by_cases eq74299169 : n = 74299169
    · subst n
      exact fromPoint.mp ((A154258.OriginalPoint74299169.exact_budget cap).mpr (by omega))
    by_cases eq86324222 : n = 86324222
    · subst n
      exact fromPoint.mp ((A154258.OriginalPoint86324222.exact_budget cap).mpr (by omega))
    by_cases eq94478604 : n = 94478604
    · subst n
      exact fromPoint.mp ((A154258.OriginalPoint94478604.exact_budget cap).mpr (by omega))
    exact bounded_mono (by omega : 196443 ≤ cap)
      (ordinary_cap_100000000 first last eq51286929 eq64809317 eq74299169 eq86324222 eq94478604)

theorem represent_100000000 {n : Nat} (first : 5 ≤ n) (last : n ≤ 100000000) :
    ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
  obtain ⟨p,s,t,hp,ho,hs,ht,hf,_,he⟩ :=
    ((uniform_100000000 976753).mpr (Nat.le_refl _) : UniformBudget 976753 100000000) n first last
  exact ⟨p,s,t,hp,ho,hs,ht,hf,he⟩

#print axioms ordinary_cap_100000000
#print axioms old_budget_fails_iff_100000000
#print axioms uniform_100000000
#print axioms represent_100000000
end A154258.SegmentedPrimeCover
