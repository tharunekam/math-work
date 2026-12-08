prelude
import Init.Classical
import Init.Omega
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Mod
import Init.Data.Nat.Lemmas

/-! Fixed-input cutoff from the anisotropy and companion properties. -/
namespace SunInertOffsetArithmetic

variable {Obstructs : Nat → Nat → Prop}
abbrev PrimeByDivisors (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem coprimeOfIndivisible {p m : Nat} (pr : PrimeByDivisors p) (hm : ¬ p ∣ m) :
    p.Coprime m := by
  rcases pr.2 (p.gcd m) (Nat.gcd_dvd_left p m) with h | h
  · exact h
  · exact False.elim (hm (h ▸ Nat.gcd_dvd_right p m))

/-- No inert prime divides a restricted offset, even when the first root is arbitrary. -/
theorem avoids_offset {p : Nat} (pr : PrimeByDivisors p) (inert : p%4=3) (x c d : Nat)
    (anisotropic : ∀ a b : Nat, p ∣ a^2+b^2 → p ∣ a ∧ p ∣ b) :
    ¬ p ∣ x^2 + (2^c*5^d)^2 := by
  have notTwo : ¬p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have notFive : ¬p ∣ 5 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<5) h
    have eq : p=3 := by omega
    exact (by decide : ¬ 3 ∣ 5) (eq ▸ h)
  have two := (coprimeOfIndivisible pr notTwo).pow_right c
  have five := (coprimeOfIndivisible pr notFive).pow_right d
  have unit : p.gcd (2^c*5^d) = 1 := two.mul_right five
  intro h
  have hy := (anisotropic _ _ h).2
  have divides := Nat.dvd_gcd (Nat.dvd_refl p) hy
  rw [unit] at divides
  have := Nat.le_of_dvd (by decide : 0<1) divides
  omega

/-- Any exact obstructing prime for a normalized residual is coprime to the fixed input. -/
theorem avoids_input {p r n x c d t : Nat} (h : Obstructs p r)
    (unpack : Obstructs p r → PrimeByDivisors p ∧ p%4=3 ∧ ∃ k u : Nat, r=p^(2*k+1)*u ∧ ¬p∣u)
    (anisotropic : ∀ a b : Nat, p ∣ a^2+b^2 → p ∣ a ∧ p ∣ b)
    (split : n=(x^2+(2^c*5^d)^2)+t*r) : ¬p ∣ n := by
  obtain ⟨pr,inert,k,u,fac,_⟩ := unpack h
  have divides : p ∣ r := by
    rw [fac,Nat.pow_succ]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
  intro hn
  rw [split] at hn
  have htr := Nat.dvd_trans divides (Nat.dvd_mul_left r t)
  exact avoids_offset pr inert x c d anisotropic ((Nat.dvd_add_iff_left htr).2 hn)

/-- A bad valuation yields an ordered pair of bad primes, each avoiding the
input, whose product divides the normalized residual. -/
theorem paired_iff {r n : Nat}
    (inert : ∀ p, Obstructs p r → p%4=3)
    (avoids : ∀ p, Obstructs p r → ¬p∣n)
    (companion : ∀ p, Obstructs p r → ∃ q, q≠p ∧ Obstructs q r ∧ p*q∣r) :
    (∃ p, Obstructs p r) ↔ ∃ p q, p+4≤q ∧ Obstructs p r ∧ Obstructs q r ∧
      p*q∣r ∧ ¬p∣n ∧ ¬q∣n := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨q,diff,hq,divides⟩ := companion p hp
    have ip := inert p hp
    have iq := inert q hq
    rcases Nat.lt_or_gt_of_ne diff with lo | hi
    · exact ⟨q,p,by omega,hq,hp,Nat.mul_comm p q ▸ divides,avoids q hq,avoids p hp⟩
    · exact ⟨p,q,by omega,hp,hq,divides,avoids p hp,avoids q hq⟩
  · rintro ⟨p,_,_,hp,_⟩
    exact ⟨p,hp⟩

/-- It suffices to inspect inert primes outside the input satisfying p(p+4) ≤ r. -/
theorem quadratic_iff {r n : Nat} (hr : r%4=1)
    (inert : ∀ p, Obstructs p r → p%4=3)
    (avoids : ∀ p, Obstructs p r → ¬p∣n)
    (companion : ∀ p, Obstructs p r → ∃ q, q≠p ∧ Obstructs q r ∧ p*q∣r) :
    (∃ p, Obstructs p r) ↔ ∃ p, ¬p∣n ∧ p*(p+4)≤r ∧ Obstructs p r := by
  constructor
  · intro h
    obtain ⟨p,q,gap,hp,_,divides,indiv,_⟩ := (paired_iff inert avoids companion).mp h
    exact ⟨p,indiv,Nat.le_trans (Nat.mul_le_mul_left p gap) (Nat.le_of_dvd (by omega) divides),hp⟩
  · rintro ⟨p,_,_,hp⟩
    exact ⟨p,hp⟩

end SunInertOffsetArithmetic
