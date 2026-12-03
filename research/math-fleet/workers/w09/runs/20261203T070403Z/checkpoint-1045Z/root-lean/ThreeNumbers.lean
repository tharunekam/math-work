import CertifiedChoose
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

namespace MO121687.ThreeCertificate
open Finset
open scoped BigOperators

def degree (n : ℕ) : ℕ := 2*n-2
def weight (w : Array ℕ) (i j : ℕ) : ℕ := w[5*i+j]?.getD 0

def leftCoeff (n D k j : ℕ) : ℕ :=
  2^n*D * CertifiedChoose.choose (degree n) k *
    CertifiedChoose.choose (degree n-k) j *
    (n-2)^k*(n-1)^j*n^(degree n-k-j)

def rightCoeff (n : ℕ) (w : Array ℕ) (k j : ℕ) : ℕ :=
  n^(degree n) * ∑ i ∈ range 5, ∑ b ∈ range 5,
    weight w i b * CertifiedChoose.choose (degree n-i-b) k *
      CertifiedChoose.choose (degree n-i-b-k+b) j

def checkRow (n D : ℕ) (w : Array ℕ) (k : ℕ) : Bool :=
  (List.range (degree n-k+1)).all (fun j => decide (rightCoeff n w k j ≤ leftCoeff n D k j))

def check (n D : ℕ) (w : Array ℕ) : Bool :=
  (List.range (degree n+1)).all (checkRow n D w)

theorem check_of_rows {n D : ℕ} {w : Array ℕ}
    (h : ∀ k ≤ degree n, checkRow n D w k = true) : check n D w = true := by
  apply List.all_eq_true.mpr
  intro k hk
  exact h k (by have := List.mem_range.mp hk; omega)

theorem coefficient_bound {n D : ℕ} {w : Array ℕ} (h : check n D w = true)
    {k j : ℕ} (hk : k ≤ degree n) (hj : j ≤ degree n-k) :
    rightCoeff n w k j ≤ leftCoeff n D k j := by
  have hr := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp hr j (List.mem_range.mpr (by omega)))

end MO121687.ThreeCertificate
