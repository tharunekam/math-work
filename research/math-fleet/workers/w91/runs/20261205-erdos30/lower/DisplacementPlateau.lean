import Mathlib.Data.Int.Order.Basic
import Lean.Elab.Tactic.Omega

/-!
An integer sequence taking steps -1 or 0, with stationary steps allowed only
at zero, has a forced positive prefix, zero plateau, and negative suffix.

This is a general lemma used by the consecutive-crop realization argument.
It is not an Erdos 30 proof and does not formalize the Singer character sums.
-/

namespace Erdos30Lower

def UnitDropOrZero (e : ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ i < m, e (i + 1) = e i - 1 ∨ (e i = 0 ∧ e (i + 1) = 0)

theorem unitDropOrZero_of_stationary_only_zero
    (e : ℕ → ℤ) (m : ℕ)
    (hstep : ∀ i < m, e (i + 1) = e i ∨ e (i + 1) = e i - 1)
    (hstationary : ∀ i < m, e (i + 1) = e i → e i = 0) :
    UnitDropOrZero e m := by
  intro i hi
  rcases hstep i hi with hs | hd
  · right
    have hz := hstationary i hi hs
    exact ⟨hz, hs.trans hz⟩
  · exact Or.inl hd

theorem unitDropOrZero_antitone_add
    (e : ℕ → ℤ) (m : ℕ) (hstep : UnitDropOrZero e m) :
    ∀ d i : ℕ, i + d ≤ m → e (i + d) ≤ e i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      simp
  | succ d ih =>
      intro i hi
      have hprev := ih i (by omega)
      have hindex : i + d < m := by omega
      have hlast : e (i + d + 1) ≤ e (i + d) := by
        rcases hstep (i + d) hindex with hd | ⟨hz, hnext⟩ <;> omega
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using le_trans hlast hprev

theorem unitDropOrZero_antitone
    (e : ℕ → ℤ) (m : ℕ) (hstep : UnitDropOrZero e m)
    {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) : e j ≤ e i := by
  have heq : i + (j - i) = j := by omega
  have h := unitDropOrZero_antitone_add e m hstep (j - i) i (by omega)
  simpa [heq] using h

theorem unitDropOrZero_shape
    (e : ℕ → ℤ) (m p t : ℕ)
    (hroom : p + t ≤ m)
    (hstep : UnitDropOrZero e m)
    (hfirst : e 0 = (p : ℤ))
    (hlast : e m = -(t : ℤ)) :
    (∀ i ≤ p, e i = (p : ℤ) - (i : ℤ)) ∧
    (∀ i, p ≤ i → i ≤ m - t → e i = 0) ∧
    (∀ j ≤ t, e (m - j) = (j : ℤ) - (t : ℤ)) := by
  have hprefix : ∀ i ≤ p, e i = (p : ℤ) - (i : ℤ) := by
    intro i
    induction i with
    | zero =>
        intro hi
        simpa using hfirst
    | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hindex : i < m := by omega
        rcases hstep i hindex with hd | ⟨hz, hnext⟩ <;> omega
  have hsuffix : ∀ j ≤ t, e (m - j) = (j : ℤ) - (t : ℤ) := by
    intro j
    induction j with
    | zero =>
        intro hj
        simpa using hlast
    | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hindex : m - (j + 1) < m := by omega
        have heq : m - (j + 1) + 1 = m - j := by omega
        rcases hstep (m - (j + 1)) hindex with hd | ⟨hz, hnext⟩
        · rw [heq] at hd
          omega
        · rw [heq] at hnext
          omega
  refine ⟨hprefix, ?_, hsuffix⟩
  intro i hpi himt
  have hpzero : e p = 0 := by simpa using hprefix p (by omega)
  have htzero : e (m - t) = 0 := by simpa using hsuffix t (by omega)
  have hupper := unitDropOrZero_antitone e m hstep hpi (by omega)
  have hlower := unitDropOrZero_antitone e m hstep himt (by omega)
  omega

end Erdos30Lower
