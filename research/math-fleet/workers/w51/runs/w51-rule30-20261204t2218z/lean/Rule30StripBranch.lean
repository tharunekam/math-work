import FormalConjectures.Other.Rule30
import Mathlib

/-! A finite eastern strip driven by a repeating center clock. The hypothesis
about distinguishable epoch windows is explicit. The separate W21 sponsor
theorem supplies it under eventual periodicity of the actual singleton.
This module uses only the defining Rule 30 update of the canonical orbit. -/

namespace W51.Rule30Strip

def cell (t j : ℕ) : Bool := Rule30.state t (j : ℤ)

def Agree (t u d : ℕ) : Prop := ∀ j ≤ d, cell t j = cell u j

private theorem step_cell (t j : ℕ) :
    cell (t + 1) (j + 1) =
      xor (cell t j) (cell t (j + 1) || cell t (j + 2)) := by
  have hl : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
  have hr : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by omega
  simp only [cell, Rule30.state_succ, Rule30.step, hl, hr]

private theorem or_eq_unless (a b c : Bool) (h : ¬ (a = false ∧ b ≠ c)) :
    (a || b) = (a || c) := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem agree_next (t u d : ℕ) (h : Agree t u d)
    (hw : cell (t + 1) 0 = cell (u + 1) 0)
    (hcut : ¬ (cell t d = false ∧ cell t (d + 1) ≠ cell u (d + 1))) :
    Agree (t + 1) (u + 1) d := by
  intro j hj
  cases j with
  | zero => exact hw
  | succ j =>
    have left_eq := h j (by omega)
    have mid_eq := h (j + 1) hj
    rw [step_cell, step_cell, ← left_eq, ← mid_eq]
    apply congrArg (xor (cell t j))
    by_cases inside : j + 2 ≤ d
    · rw [h (j + 2) inside]
    · have boundary : j + 1 = d := by omega
      have exterior : j + 2 = d + 1 := by omega
      rw [boundary, exterior]
      exact or_eq_unless _ _ _ hcut

/-- If two equal strips with equal future clocks eventually disagree at site
one, a common white boundary site must have seen different exterior bits. -/
theorem cut_of_discrepancy (t u d length : ℕ) (hd : 0 < d)
    (initial : Agree t u d)
    (clock : ∀ r ≤ length, cell (t + r) 0 = cell (u + r) 0)
    (different : cell (t + length) 1 ≠ cell (u + length) 1) :
    ∃ r < length, Agree (t + r) (u + r) d ∧
      cell (t + r) d = false ∧ cell (t + r) (d + 1) ≠ cell (u + r) (d + 1) := by
  classical
  by_contra absent
  have throughout : ∀ r ≤ length, Agree (t + r) (u + r) d := by
    intro r
    induction r with
    | zero => intro _; simpa using initial
    | succ r ih =>
      intro hr
      have prev := ih (by omega)
      have noCut : ¬ (cell (t + r) d = false ∧
          cell (t + r) (d + 1) ≠ cell (u + r) (d + 1)) :=
        fun hc => absent ⟨r, by omega, prev, hc⟩
      have hw := clock (r + 1) hr
      simp only [Nat.add_succ] at hw ⊢
      exact agree_next (t + r) (u + r) d prev hw noCut
  exact different ((throughout length (Nat.le_refl _)) 1 (by omega))

/-- In a block of 2^d+1 epoch starts, two width-d states coincide. -/
private theorem repeat_strip (d s : ℕ) (word : ℕ → Fin d → Bool) :
    ∃ i j : ℕ, s ≤ i ∧ i < j ∧ j ≤ s + 2 ^ d ∧ word i = word j := by
  classical
  let f : Fin (2 ^ d + 1) → (Fin d → Bool) := fun i => word (s + i.val)
  have not_injective : ¬ Function.Injective f := by
    intro hinj
    have cards := Fintype.card_le_of_injective f hinj
    have impossible : 2 ^ d + 1 ≤ 2 ^ d := by simpa using cards
    omega
  have pair : ∃ a b : Fin (2 ^ d + 1), f a = f b ∧ a ≠ b := by
    by_contra no_pair
    apply not_injective
    intro a b hab
    by_contra hne
    exact no_pair ⟨a, b, hab, hne⟩
  obtain ⟨a, b, hab, hne⟩ := pair
  have hav := a.isLt
  have hbv := b.isLt
  have hvals : a.val ≠ b.val := fun he => hne (Fin.ext he)
  change word (s + a.val) = word (s + b.val) at hab
  by_cases order : a.val < b.val
  · exact ⟨s + a.val, s + b.val, by omega, by omega, by omega, hab⟩
  · exact ⟨s + b.val, s + a.val, by omega, by omega, by omega, hab.symm⟩

/-- Under the aligned-window hypothesis for this n, every admissible
eastern depth has a short-lag repeated strip with different continuation.
Here s is an epoch start, while r is a tick offset inside the window. -/
theorem bounded_strip_branch (N p n K s d : ℕ) (hd : 0 < d)
    (room : s + 2 ^ d ≤ n + K)
    (period : ∀ t : ℕ, N ≤ t → Rule30.centerColumn (t + p) = Rule30.centerColumn t)
    (windows : ∀ i j : ℕ, i < j → j ≤ n + K →
      ∃ h < p * n, cell (N + p * i + h) 1 ≠ cell (N + p * j + h) 1) :
    ∃ i j r : ℕ, s ≤ i ∧ i < j ∧ j ≤ s + 2 ^ d ∧ r < p * n ∧
      Agree (N + p * i + r) (N + p * j + r) d ∧
      cell (N + p * i + r) d = false ∧
      cell (N + p * i + r) (d + 1) ≠ cell (N + p * j + r) (d + 1) := by
  have aligned (i r : ℕ) : cell (N + p * i + r) 0 = cell (N + r) 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, show N + (p * i + p) + r = (N + p * i + r) + p by omega]
      exact (period (N + p * i + r) (by omega)).trans ih
  let word : ℕ → Fin d → Bool := fun i k => cell (N + p * i) (k.val + 1)
  obtain ⟨i, j, hi, hij, hj, heq⟩ := repeat_strip d s word
  have walls (r : ℕ) : cell (N + p * i + r) 0 = cell (N + p * j + r) 0 :=
    (aligned i r).trans (aligned j r).symm
  have initial : Agree (N + p * i) (N + p * j) d := by
    intro k hk
    cases k with
    | zero => simpa using walls 0
    | succ k =>
      exact congrFun heq (⟨k, by omega⟩ : Fin d)
  obtain ⟨h, hh, hdiff⟩ := windows i j hij (hj.trans room)
  obtain ⟨r, hr, common, white, exterior⟩ :=
    cut_of_discrepancy (N + p * i) (N + p * j) d h hd initial (fun r _ => walls r) hdiff
  exact ⟨i, j, r, hi, hij, hj, hr.trans hh, common, white, exterior⟩

#print axioms bounded_strip_branch

end W51.Rule30Strip
