module

public import ExactGap
import all ExactGap

public section

namespace A154258.Gap

private theorem eight_steps (i : ℕ) : 16 * Nat.fib i ≤ Nat.fib (i + 8) := by
  have hdouble (j : ℕ) : 2 * Nat.fib j ≤ Nat.fib (j + 2) := by
    rw [Nat.fib_add_two]
    have := @Nat.fib_le_fib_succ j
    omega
  have h₀ := hdouble i
  have h₂ := hdouble (i + 2)
  have h₄ := hdouble (i + 4)
  have h₆ := hdouble (i + 6)
  rw [show i + 2 + 2 = i + 4 by omega] at h₂
  rw [show i + 4 + 2 = i + 6 by omega] at h₄
  rw [show i + 6 + 2 = i + 8 by omega] at h₆
  omega

/-- Outside a fixed-width index diagonal the larger term is at least sixteen times the smaller. -/
theorem off_diagonal_gap {s t : ℕ} (ht : 2 ≤ t)
    (h : s + 10 ≤ 2 * t ∨ 2 * t + 10 ≤ s) :
    16 * Nat.fib s ≤ Nat.fib t ^ 2 ∨ 16 * Nat.fib t ^ 2 ≤ Nat.fib s := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, t = a + 2 := ⟨t - 2, by omega⟩
  have ⟨hlo, hhi⟩ := square_brackets a
  rcases h with hl | hr
  · left
    have h₁ := eight_steps s
    have h₂ := Nat.fib_mono (show s + 8 ≤ 2 * a + 2 by omega)
    omega
  · right
    have h₁ := eight_steps (2 * a + 3)
    have h₂ := Nat.fib_mono (show 2 * a + 3 + 8 ≤ s by omega)
    omega

/-- Each retained triple can be ordered to meet the two decoder inequalities. -/
private theorem sort_large {p s t P : ℕ} (hp : p ≤ P) (hs : 8*P+5 ≤ s) (ht : 8*P+5 ≤ t)
    (hd : s + 10 ≤ 2 * t ∨ 2 * t + 10 ≤ s) :
    ∃ x y : Bool × ℕ, 3 ≤ x.2 ∧ 3 ≤ y.2 ∧
      8 * (value y + p) < value x ∧ 8 * p < value y ∧
      value x + value y + p = p + Nat.fib s + Nat.fib t ^ 2 ∧
      ((x = (false,s) ∧ y = (true,t)) ∨ (x = (true,t) ∧ y = (false,s))) := by
  have hs' := Nat.le_fib_self (show 5 ≤ s by omega)
  have ht' := Nat.le_fib_self (show 5 ≤ t by omega)
  have hsquare := Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.fib t)
  rcases off_diagonal_gap (by omega : 2 ≤ t) hd with h | h
  · refine ⟨(true,t),(false,s),by change 3 ≤ t; omega,by change 3 ≤ s; omega,?_,?_,?_,
      Or.inr ⟨rfl,rfl⟩⟩ <;> simp [value] <;> omega
  · refine ⟨(false,s),(true,t),by change 3 ≤ s; omega,by change 3 ≤ t; omega,?_,?_,?_,
      Or.inl ⟨rfl,rfl⟩⟩ <;> simp [value] <;> omega

/-- Distinct triples with bounded remainders cannot collide away from the two
bounded index strips and the fixed diagonal strip. No primality assumption is needed. -/
theorem off_diagonal_injective {p q s t u v P : ℕ} (hp : p ≤ P) (hq : q ≤ P)
    (hs : 8*P+5 ≤ s) (ht : 8*P+5 ≤ t) (hu : 8*P+5 ≤ u) (hv : 8*P+5 ≤ v)
    (hst : s + 10 ≤ 2*t ∨ 2*t + 10 ≤ s) (huv : u + 10 ≤ 2*v ∨ 2*v + 10 ≤ u)
    (he : p + Nat.fib s + Nat.fib t ^ 2 = q + Nat.fib u + Nat.fib v ^ 2) :
    p = q ∧ s = u ∧ t = v := by
  obtain ⟨x,y,hx,hy,hmaj,hmin,hxy,hor⟩ := sort_large hp hs ht hst
  obtain ⟨z,w,hz,hw,hmaj',hmin',hzw,hor'⟩ := sort_large hq hu hv huv
  obtain ⟨he1,he2,hpq⟩ := separated_triples_injective hx hy hz hw hmaj hmaj' hmin hmin'
    (hxy.trans (he.trans hzw.symm))
  rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hor' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all

end A154258.Gap

#print axioms A154258.Gap.off_diagonal_gap
#print axioms A154258.Gap.off_diagonal_injective
