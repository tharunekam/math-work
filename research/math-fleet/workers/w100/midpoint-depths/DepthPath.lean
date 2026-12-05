import W100IntervalCommon
namespace SpectralAudit.Depth
open SpectralAudit.IntervalPolynomial
theorem increase (n : Nat) (p : List Rat) (ok : check n p = true) : check (n+1) p = true := by
  induction n generalizing p with
  | zero =>
    change decide (0 ≤ lower p) = true at ok
    change (decide (0 ≤ lower p) || _) = true
    simp only [ok, Bool.true_or]
  | succ n ih =>
    change (decide (0 ≤ lower p) ||
      (check n (affine 0 (1/2) p) && check n (affine (1/2) (1/2) p))) = true at ok
    change (decide (0 ≤ lower p) ||
      (check (n+1) (affine 0 (1/2) p) && check (n+1) (affine (1/2) (1/2) p))) = true
    simp only [Bool.or_eq_true, Bool.and_eq_true] at ok ⊢
    exact ok.elim Or.inl (fun h => Or.inr ⟨ih _ h.1, ih _ h.2⟩)

theorem extend {a b : Nat} (le : a ≤ b) (p : List Rat) (ok : check a p = true) : check b p = true := by
  induction le with
  | refl => exact ok
  | step _ ih => exact increase _ p ih

theorem all_smaller_fail {a : Nat} (p : List Rat) (fail : check a p = false) :
    ∀ k ≤ a, check k p = false := by
  intro k hk
  cases eq : check k p with
  | false => rfl
  | true =>
    have impossible := extend hk p eq
    rw [fail] at impossible
    contradiction
end SpectralAudit.Depth

namespace SpectralAudit.Depth
open IntervalPolynomial
noncomputable def failingPath : List Bool → List Rat → Bool
  | [], p => !(decide (0 ≤ lower p))
  | b::tail, p => !(decide (0 ≤ lower p)) &&
      failingPath tail (affine (if b then (1/2) else 0) (1/2) p)

theorem failingPath_sound (moves : List Bool) (p : List Rat) :
    failingPath moves p = true → check moves.length p = false := by
  induction moves generalizing p with
  | nil =>
    intro h
    change (!(decide (0 ≤ lower p))) = true at h
    change decide (0 ≤ lower p) = false
    cases v : decide (0 ≤ lower p) <;> simp_all
  | cons b tail ih =>
    intro h
    change (!(decide (0 ≤ lower p)) && _) = true at h
    rw [Bool.and_eq_true] at h
    have hlow : decide (0 ≤ lower p) = false := by
      cases v : decide (0 ≤ lower p) <;> simp_all
    have child := ih _ h.2
    cases b <;> simp_all [check]
#print axioms failingPath_sound
end SpectralAudit.Depth
