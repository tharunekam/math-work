import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace A154258.FirstShift

def shift (s t : ℕ) : ℕ := Nat.fib s + Nat.fib t ^ 2

/-- Arbitrarily large original inputs have exactly h as their least shift
among all representations with an odd prime and admissible Fibonacci indices. -/
def Occurs (h : ℕ) : Prop :=
  ∀ bound : ℕ, ∃ n p s t : ℕ, bound < n ∧ p.Prime ∧ Odd p ∧
    1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
    shift s t = h ∧ p + shift s t = n ∧
    ∀ p' u v : ℕ, p'.Prime → Odd p' → 1 < u → 1 < v →
      (Odd (Nat.fib u) ∨ Odd (Nat.fib v)) →
      p' + shift u v = n → h ≤ shift u v

abbrev Check (M r h : ℕ) : Prop :=
  ∀ i j : Fin 26, 1 < i.val → 1 < j.val →
    (Nat.fastFib i.val % 2 = 1 ∨ Nat.fastFib j.val % 2 = 1) →
    Nat.fastFib i.val + Nat.fastFib j.val ^ 2 < h →
    1 < (r + (h - (Nat.fastFib i.val + Nat.fastFib j.val ^ 2))).gcd M

private theorem odd_of_mod {n : ℕ} (h : n % 2 = 1) : Odd n := by
  exact ⟨n/2, by omega⟩

private theorem mod_of_odd {n : ℕ} (h : Odd n) : n % 2 = 1 := by
  obtain ⟨k,hk⟩ := h
  omega

theorem certify {M r h s t : ℕ} (hM : 0 < M) (unit : r.Coprime M)
    (hcut : h < Nat.fib 26) (hs : 1 < s) (ht : 1 < t)
    (eligible : Nat.fib s % 2 = 1 ∨ Nat.fib t % 2 = 1)
    (shift_eq : shift s t = h) (checked : Check M r h) : Occurs h := by
  intro bound
  obtain ⟨p, hpbig, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq
    (bound+M+2) hM.ne' unit
  refine ⟨p+h, p, s, t, by omega, hp, hp.odd_of_ne_two (by omega), hs, ht,
    eligible.imp odd_of_mod odd_of_mod, shift_eq, by rw [shift_eq], ?_⟩
  intro p' u v hp' _ hu hv heq hsum
  by_contra! small
  have hu' : u < 26 := by
    by_contra! hu'
    have a := Nat.fib_mono hu'
    dsimp [shift] at small
    omega
  have hv' : v < 26 := by
    by_contra! hv'
    have a := Nat.fib_mono hv'
    have b := Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.fib v)
    dsimp [shift] at small
    omega
  have hcovered : 1 < (r + (h-shift u v)).gcd M := by
    have chk := checked ⟨u, hu'⟩ ⟨v, hv'⟩ hu hv
    simp only [Nat.fastFib_eq] at chk
    exact chk (heq.imp mod_of_odd mod_of_odd) small
  let q := (r + (h-shift u v)).gcd M
  have hqM : q ∣ M := Nat.gcd_dvd_right _ _
  have hq : q ∣ r + (h-shift u v) := Nat.gcd_dvd_left _ _
  have hdiv := ((hm.add_right (h-shift u v)).dvd_iff hqM).mpr hq
  have hres : p' = p + (h-shift u v) := by omega
  have hqp : q ∣ p' := by
    rw [hres]
    exact hdiv
  have hbound := Nat.le_of_dvd hM hqM
  have hbig : 1 < q := hcovered
  rcases (Nat.dvd_prime hp').mp hqp with one | same <;> omega

#print axioms certify
end A154258.FirstShift
