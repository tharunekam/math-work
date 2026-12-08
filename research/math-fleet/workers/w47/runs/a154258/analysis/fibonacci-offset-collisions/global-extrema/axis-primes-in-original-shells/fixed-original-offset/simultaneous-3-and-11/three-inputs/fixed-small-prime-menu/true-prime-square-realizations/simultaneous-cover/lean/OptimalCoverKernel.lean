import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card

namespace A154258.OptimalCover

/-- An original odd-prime representation with specified Fibonacci shift. -/
def Outcome (m h u : ℕ) : Prop :=
  u < 9000 ∧ ∃ p i j : ℕ, p.Prime ∧ Odd p ∧ 1 < i ∧ 1 < j ∧
    (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ Nat.fib i+(Nat.fib j)^2=u ∧ p+u=m^2+h

def menu : Finset (ℕ × ℕ) := ([(3,93),(3,381),(3,297),(3,585),(3,5337),(3,3635),(11,59),(11,991),(11,6769),(11,635),(11,1661),(11,779),(11,1211),(11,7921),(11,3635),(11,7955),(11,8531),(27,5),(27,237),(27,1601),(27,4185),(27,65),(27,779),(27,1245),(27,3635),(27,5609),(27,7929),(27,8531)] : List (ℕ×ℕ)).toFinset
def eleven : Finset ℕ := ([59,991,6769,635,1661,779,1211,7921,3635,7955,8531] : List ℕ).toFinset

def Covers (roots : Finset ℕ) : Prop :=
  ∀ h u : ℕ, (h,u) ∈ menu → ∃ m ∈ roots, Outcome m h u

def AtMostOne (m h : ℕ) : Prop := ∀ u v : ℕ, Outcome m h u → Outcome m h v → u=v

theorem menu_size : menu.card=28 ∧ eleven.card=11 := by decide +kernel

private theorem eleven_in_menu : ∀ u : ↥eleven, (11,u.val)∈menu := by decide +kernel

/-- A cover by roots with exactly one allowed outcome at the second input needs eleven roots. -/
theorem necessary (roots : Finset ℕ) (covers : Covers roots)
    (unique : ∀ m ∈ roots, AtMostOne m 11) : 11 ≤ roots.card := by
  classical
  have hit (u : ↥eleven) : ∃ m : ↥roots, Outcome m.val 11 u.val := by
    obtain ⟨m,hm,ok⟩ := covers 11 u.val (eleven_in_menu u)
    exact ⟨⟨m,hm⟩,ok⟩
  let f : ↥eleven → ↥roots := fun u => Classical.choose (hit u)
  have marked (u : ↥eleven) : Outcome (f u).val 11 u.val := Classical.choose_spec (hit u)
  have injective : Function.Injective f := by
    intro u v same
    apply Subtype.ext
    apply unique (f v).val (f v).property
    · simpa only [same] using marked u
    · exact marked v
  have bound := Fintype.card_le_of_injective f injective
  simpa only [Fintype.card_coe,menu_size.2] using bound

#print axioms necessary
end A154258.OptimalCover
