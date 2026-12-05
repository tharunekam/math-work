import StateBase
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp

namespace OMA.W95.SimplePart

private theorem ratio_mul_den (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((∏ p ∈ S, p : ℕ) : ℚ) =
    ((∏ p ∈ S, (p+1) : ℕ) : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hA := hS a (Finset.mem_insert_self a s)
    have h0 : (a : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1 : (1+1/(a:ℚ)) * a = a + 1 := by field_simp
    simp only [Finset.prod_insert ha, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((1 + 1/(a:ℚ)) * a) * ((∏ p ∈ s, (1 + 1/(p:ℚ))) * ((∏ p ∈ s, p : ℕ) : ℚ)) := by ring
      _ = _ := by rw [h1, h]

/-- Consumes the forest bound in the exact units used by the finite checker's tail nodes. -/
theorem state_tail {C : OMA.W95.SimplePart 167772161}
    (remainder : ∀ (P : Finset ℕ), P ⊆ C.primes → ∀ M : ℚ, 0 < M →
      2*M ≤ (167772161:ℚ)^2 → (∀ x ∈ C.primes \ P, M < (x:ℚ)) →
      2*((roots P).card:ℚ)+12 < M →
      (∏ x ∈ C.primes \ P, (1 + 1/(x:ℚ))) ≤ M/(M-(2*((roots P).card:ℚ)+12)))
    {rs : List ℕ} {n d l : ℕ} (s : State C rs n d l)
    (ok : Phantom167.tailOK rs n d l = true) : False := by
  let P := primesBelow C l
  let X := C.primes \ P
  let M := l - 1
  let k := 2 * rs.length + 12
  have ok' : k < M ∧ 2*M ≤ 167772161^2 ∧
      n*M*1000000000000 < d*(M-k)*1999999999999 := by
    exact of_decide_eq_true ok
  have hroots : (roots P).card = rs.length := by
    rw [← s.rootset]
    exact List.toFinset_card_of_nodup s.nodup
  have kq : 2 * ((roots P).card : ℚ)+12 = (k:ℚ) := by rw [hroots]; norm_cast
  have hm : 0 < M := by omega
  have hx : ∀ x ∈ X, (M:ℚ) < (x:ℚ) := by
    intro x hx
    obtain ⟨hs, hh⟩ := Finset.mem_sdiff.mp hx
    have hxl : l ≤ x := by
      by_contra! h
      exact hh (Finset.mem_filter.mpr ⟨hs,h⟩)
    have : M < x := by dsimp [M] at *; omega
    exact_mod_cast this
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hR := remainder P hP (M:ℚ) (by exact_mod_cast hm)
    (by exact_mod_cast ok'.2.1) hx (by rw [kq]; exact_mod_cast ok'.1)
  rw [kq] at hR
  have hdiff : 0 < (M:ℚ) - (k:ℚ) := sub_pos.mpr (by exact_mod_cast ok'.1)
  have hR' := (le_div_iff₀ hdiff).mp hR
  let N := ∏ p ∈ X, (p+1)
  let D := ∏ p ∈ X, p
  have hXp : ∀ p ∈ X, 0 < p := by
    intro p hp
    exact (C.elementary p (Finset.mem_sdiff.mp hp).1).1.pos
  have hD : 0 < D := Finset.prod_pos hXp
  have hDq : 0 < (D : ℚ) := by exact_mod_cast hD
  have htrans : (N:ℚ) * ((M:ℚ)-(k:ℚ)) ≤ (D:ℚ)*M := by
    have he : (∏ p ∈ X, (1+1/(p:ℚ))) * (D:ℚ) = (N:ℚ) := ratio_mul_den X hXp
    change (∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ)) ≤ (M:ℚ) at hR'
    rw [← he]
    calc
      _ = ((∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ))) * D := by ring
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hR' hDq.le
  have hdiffNat : (N * (M-k) : ℕ) ≤ D*M := by
    exact_mod_cast (show (N:ℚ) * ((M-k:ℕ):ℚ) ≤ (D:ℚ)*M from by rwa [Nat.cast_sub ok'.1.le])
  have hden : D*d = ∏ p ∈ C.primes, p := by rw [s.den]; exact Finset.prod_sdiff hP
  have hnum : N*n = ∏ p ∈ C.primes, (p+1) := by rw [s.num]; exact Finset.prod_sdiff hP
  have hw := C.window.1
  rw [← hden, ← hnum] at hw
  have a := Nat.mul_lt_mul_of_pos_right hw (Nat.sub_pos_of_lt ok'.1)
  have b := Nat.mul_le_mul_right (1000000000000*n) hdiffNat
  have c := Nat.mul_lt_mul_of_pos_right ok'.2.2 hD
  nlinarith only [a,b,c]

end OMA.W95.SimplePart

#print axioms OMA.W95.SimplePart.state_tail
