import ResidualCatalog
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat A154258.Five

private abbrev CoversAt (n m : Nat) (f : Fin m → Nat) :=
  ∀ s : Fin 12, ∀ t : Fin 8, 2 ≤ s.val → 2 ≤ t.val →
  (fib s.val % 2 = 1 ∨ fib t.val % 2 = 1) →
  let h := fib s.val + fib t.val ^ 2
  3 ≤ n - h → (n - h) % 2 = 1 → ∃ j, 1 < f j ∧ f j ∣ n - h

private theorem covered_one {n m h : Nat} (small : n ≤ 91) (f : Fin m → Nat)
    (cover : CoversAt n m f) (eligible : Eligible h) (size : 3 ≤ n - h)
    (residual : Odd (n - h)) : ∃ j, 1 < f j ∧ f j ∣ n - h := by
  obtain ⟨s, t, hs, ht, odd, value⟩ := eligible
  have si : s < 12 := by
    by_contra! h
    have large := fib_mono h
    change 144 ≤ fib s at large
    omega
  have ti : t < 8 := by
    by_contra! h
    have large := fib_mono h
    change 21 ≤ fib t at large
    have square : 441 ≤ fib t ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul large large
    omega
  have par : fib s % 2 = 1 ∨ fib t % 2 = 1 := by
    rcases odd with ⟨a, e⟩ | ⟨a, e⟩ <;> omega
  obtain ⟨a, e⟩ := residual
  have modTwo : (n - h) % 2 = 1 := by omega
  rw [← value] at modTwo size ⊢
  exact cover ⟨s, si⟩ ⟨t, ti⟩ hs ht par size modTwo

private theorem impossible {n m k limit : Nat} (small : n ≤ 91) (less : m < k)
    (f : Fin m → Nat) (cover : CoversAt n m f) :
    ¬ CandidateConclusion k limit n := by
  rintro ⟨w, items, paired⟩
  have factors (i : Fin k) : ∃ j, 1 < f j ∧ f j ∣ n - w i :=
    covered_one small f cover (items i).1 (items i).2.2.1 (items i).2.2.2
  choose color nontrivial divides using factors
  have injective : Function.Injective color := by
    intro i j same
    by_contra different
    have common := divides j
    rw [← same] at common
    have divisor := Nat.dvd_gcd (divides i) common
    have coprime : Coprime (n - w i) (n - w j) := by
      rcases lt_or_gt_of_ne different with lt | gt
      · exact (paired i j lt).2
      · exact (paired j i gt).2.symm
    rw [coprime.gcd_eq_one] at divisor
    have bound := Nat.le_of_dvd Nat.one_pos divisor
    have large := nontrivial i
    omega
  have count := Fintype.card_le_of_injective color injective
  simp only [Fintype.card_fin] at count
  omega

private def sixColors (j : Fin 6) : Nat := #[3, 5, 41, 43, 59, 61][j.val]!
private def sevenColors (j : Fin 7) : Nat := #[3, 5, 11, 53, 61, 79, 89][j.val]!

theorem no_seven_at_68 (limit : Nat) : ¬ CandidateConclusion 7 limit 68 :=
  impossible (by decide) (by decide : 6 < 7) sixColors (by decide +kernel)

theorem no_eight_at_91 (limit : Nat) : ¬ CandidateConclusion 8 limit 91 :=
  impossible (by decide) (by decide : 7 < 8) sevenColors (by decide +kernel)

/-- Every prescribed family of divisors can be avoided at one genuine bounded shift. -/
def AvoidsDivisors (m limit n : Nat) : Prop :=
  ∀ d : Fin m → Nat, (∀ j, 1 < d j) → ∃ h,
    Eligible h ∧ h ≤ limit ∧ 3 ≤ n - h ∧ Odd (n - h) ∧ ∀ j, ¬ d j ∣ n - h

private theorem obstruct_avoidance {n m limit : Nat} (bound : n ≤ 91)
    (d : Fin m → Nat) (large : ∀ j, 1 < d j) (cover : CoversAt n m d) :
    ¬ AvoidsDivisors m limit n := by
  intro avoids
  obtain ⟨h, eligible, _, size, odd, safe⟩ := avoids d large
  obtain ⟨j, _, divides⟩ := covered_one bound d cover eligible size odd
  exact safe j divides

theorem cannot_avoid_six_at_68 (limit : Nat) : ¬ AvoidsDivisors 6 limit 68 :=
  obstruct_avoidance (by decide) sixColors (by decide +kernel) (by decide +kernel)

theorem cannot_avoid_seven_at_91 (limit : Nat) : ¬ AvoidsDivisors 7 limit 91 :=
  obstruct_avoidance (by decide) sevenColors (by decide +kernel) (by decide +kernel)

#print axioms no_seven_at_68
#print axioms no_eight_at_91
end A154258.ResidueCertificate
