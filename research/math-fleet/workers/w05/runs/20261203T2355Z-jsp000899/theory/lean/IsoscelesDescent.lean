import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace IsoscelesDescent

theorem rational_model (r s : ℚ) (h : (1 + 3*r^2)*(1 + 3*s^2) = 16) :
    (3*r*s*(1+3*r^2))^2 = (-3*r^2)*(-3*r^2-1)*(-3*r^2+15) := by
  linear_combination (3*r^2*(1+3*r^2))*h

private theorem mod16neg : ∀ u v n : ZMod 16,
    u.val % 2 = 1 ∨ v.val % 2 = 1 →
    n^2 ≠ -u^4 + 14*u^2*v^2 + 15*v^4 := by decide

private theorem mod8first : ∀ u v n : ZMod 8, u.val % 2 = 1 →
    n^2 ≠ 2*u^4 - 28*u^2*v^2 + 128*v^4 := by decide

private theorem mod8second : ∀ u v n : ZMod 8,
    u.val % 2 = 1 → v.val % 2 = 1 →
    n^2 ≠ 2*u^4 - 7*u^2*v^2 + 8*v^4 := by decide

private theorem mod8third : ∀ u v n : ZMod 8, v.val % 2 = 1 →
    n^2 ≠ 8*u^4 - 7*u^2*v^2 + 2*v^4 := by decide

private theorem parity8 (u : ℤ) (h : u % 2 = 1) :
    (u : ZMod 8).val % 2 = 1 := by
  have hv := ZMod.val_intCast (n := 8) u
  omega

private theorem parity16 (u : ℤ) (h : u % 2 = 1) :
    (u : ZMod 16).val % 2 = 1 := by
  have hv := ZMod.val_intCast (n := 16) u
  omega

theorem negative_class_excluded (u v n : ℤ) (h : u % 2 = 1 ∨ v % 2 = 1) :
    n^2 ≠ -u^4 + 14*u^2*v^2 + 15*v^4 := by
  intro e
  have he := congrArg (fun k : ℤ => (k : ZMod 16)) e
  push_cast at he
  exact mod16neg u v n (h.imp (parity16 u) (parity16 v)) he

private theorem half_square (n t : ℤ) (e : n^2 = 4*t) :
    ∃ k : ℤ, n = 2*k ∧ k^2 = t := by
  have hn : (2:ℤ) ∣ n*n := ⟨2*t, by linear_combination e⟩
  have h := Int.prime_two.dvd_or_dvd hn
  obtain ⟨k,hk⟩ := h.elim id id
  refine ⟨k,hk,?_⟩
  rw [hk] at e
  ring_nf at e ⊢
  omega

theorem positive_class_excluded (u v n : ℤ) (h : u % 2 = 1 ∨ v % 2 = 1) :
    n^2 ≠ 2*u^4 - 28*u^2*v^2 + 128*v^4 := by
  intro eqn
  have ev : u % 2 ≠ 1 := by
    intro hu
    have he := congrArg (fun k : ℤ => (k : ZMod 8)) eqn
    push_cast at he
    exact mod8first u v n (parity8 u hu) he
  have hv : v % 2 = 1 := h.resolve_left ev
  have hu : u = 2*(u/2) := by omega
  set a := u/2
  let b := 2*a^4 - 7*a^2*v^2 + 8*v^4
  have en : n^2 = 4*(4*b) := by
    dsimp [b]
    change u = 2*a at hu
    rw [hu] at eqn
    linear_combination eqn
  obtain ⟨_,_,ek⟩ := half_square n (4*b) en
  obtain ⟨k,_,eb⟩ := half_square _ b ek
  have ea : a % 2 ≠ 1 := by
    intro ha
    have he := congrArg (fun t : ℤ => (t : ZMod 8)) eb
    dsimp [b] at he
    push_cast at he
    exact mod8second a v k (parity8 a ha) (parity8 v hv) he
  have ha : a = 2*(a/2) := by omega
  set c := a/2
  let b' := 8*c^4 - 7*c^2*v^2 + 2*v^4
  have ec : k^2 = 4*b' := by
    change a = 2*c at ha
    dsimp [b] at eb
    rw [ha] at eb
    dsimp [b']
    linear_combination eb
  obtain ⟨m,_,em⟩ := half_square _ b' ec
  have he := congrArg (fun t : ℤ => (t : ZMod 8)) em
  dsimp [b'] at he
  push_cast at he
  exact mod8third c v m (parity8 v hv) he

#print axioms rational_model
#print axioms negative_class_excluded
#print axioms positive_class_excluded
end IsoscelesDescent
