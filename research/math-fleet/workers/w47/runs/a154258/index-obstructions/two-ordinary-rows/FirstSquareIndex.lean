import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A154258.FirstSquareIndex

def shift (s t : Nat) : Nat := Nat.fib s + Nat.fib t ^ 2

def Occurs (rows : List Nat) (e T : Nat) : Prop :=
  ∀ bound, ∃ n p s : Nat, bound < n ∧ n % 2 = e ∧ s ∈ rows ∧
    p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < T ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib T)) ∧
    p + shift s T = n ∧
    ∀ p' s' t' : Nat, p'.Prime → Odd p' → s' ∈ rows → 1 < s' → 1 < t' →
      (Odd (Nat.fib s') ∨ Odd (Nat.fib t')) → p' + shift s' t' = n → T ≤ t'

def checkEarlier (rows : List Nat) (M r h T : Nat) : Bool :=
  rows.all fun u => (List.range T).all fun v =>
    let b := Nat.fastFib u + Nat.fastFib v ^ 2
    decide (1 < v → (Nat.fastFib u % 2 = 1 ∨ Nat.fastFib v % 2 = 1) →
      b ≤ h ∧ 1 < (r + (h - b)).gcd M)

private theorem odd_of_mod {n : Nat} (h : n % 2 = 1) : Odd n := ⟨n / 2, by omega⟩
private theorem mod_of_odd {n : Nat} (h : Odd n) : n % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  omega

theorem certify {rows : List Nat} {M r h s T e : Nat}
    (positive : 0 < M) (even : 2 ∣ M) (unit : r.Coprime M)
    (parity : (r+h) % 2 = e) (mem : s ∈ rows) (hs : 1 < s) (ht : 1 < T)
    (eligible : Nat.fastFib s % 2 = 1 ∨ Nat.fastFib T % 2 = 1)
    (shift_eq : Nat.fastFib s + Nat.fastFib T ^ 2 = h)
    (checked : checkEarlier rows M r h T = true) : Occurs rows e T := by
  intro bound
  obtain ⟨p, large, prime, prime_mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (bound + M + 2) positive.ne' unit
  have par : (p + h) % 2 = e :=
    (show (p + h) % 2 = (r + h) % 2 from (prime_mod.add_right h).of_dvd even).trans parity
  simp only [Nat.fastFib_eq] at eligible shift_eq
  have match' : shift s T = h := shift_eq
  refine ⟨p+h, p, s, by omega, par, mem, prime, prime.odd_of_ne_two (by omega), hs, ht,
    eligible.imp odd_of_mod odd_of_mod, by rw [match'], ?_⟩
  intro p' u v hp' _ hu _ hv hel hsum
  by_contra! early
  have check := List.all_eq_true.mp (List.all_eq_true.mp checked u hu) v (List.mem_range.mpr early)
  have z : shift u v ≤ h ∧ 1 < (r + (h - shift u v)).gcd M := by
    have step : 1 < v → (Nat.fastFib u % 2 = 1 ∨ Nat.fastFib v % 2 = 1) →
        Nat.fastFib u + Nat.fastFib v^2 ≤ h ∧
        1 < (r + (h - (Nat.fastFib u + Nat.fastFib v^2))).gcd M := of_decide_eq_true check
    simp only [Nat.fastFib_eq] at step
    exact step hv (hel.imp mod_of_odd mod_of_odd)
  let q := (r + (h - shift u v)).gcd M
  have qm : q ∣ M := Nat.gcd_dvd_right _ _
  have qr : q ∣ r + (h - shift u v) := Nat.gcd_dvd_left _ _
  have covers := ((prime_mod.add_right (h - shift u v)).dvd_iff qm).mpr qr
  have hsmall : shift u v ≤ h := z.1
  have residue : p' = p + (h - shift u v) := by omega
  have divides : q ∣ p' := by
    rw [residue]
    exact covers
  have upper := Nat.le_of_dvd positive qm
  have lower : 1 < q := z.2
  rcases (Nat.dvd_prime hp').mp divides with one | same <;> omega

end A154258.FirstSquareIndex
#print axioms A154258.FirstSquareIndex.certify
