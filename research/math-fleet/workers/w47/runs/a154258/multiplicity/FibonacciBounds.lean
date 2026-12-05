module

prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

theorem odd_at_three_mul_add_one (f : Nat → Nat) (one : f 1 = 1)
    (rec : ∀ n, f (n+2) = f n + f (n+1)) (i : Nat) : f (3*i+1) % 2 = 1 := by
  induction i with
  | zero => change f 1 % 2 = 1; rw [one]
  | succ i ih =>
    let a := 3*i+1
    change f a % 2 = 1 at ih
    rw [show 3*(i+1)+1 = a+3 by dsimp [a]; omega]
    have h2 := rec a
    have h3 : f (a+3) = f (a+1) + f (a+2) := rec (a+1)
    omega

theorem le_two_pow (f : Nat → Nat) (zero : f 0 = 0) (one : f 1 = 1)
    (rec : ∀ n, f (n+2) = f n + f (n+1)) (i : Nat) : f i ≤ 2^i := by
  have mono (n : Nat) : f n ≤ f (n+1) := by
    cases n with
    | zero => change f 0 ≤ f 1; simp [zero,one]
    | succ n => change f (n+1) ≤ f (n+2); have h := rec n; omega
  induction i with
  | zero => simp [zero]
  | succ i ih =>
    cases i with
    | zero => change f 1 ≤ 2; simp [one]
    | succ i =>
      change f (i+1) ≤ 2^(i+1) at ih
      change f (i+2) ≤ 2^((i+1)+1)
      calc
        f (i+2) = f i + f (i+1) := rec i
        _ ≤ f (i+1) + f (i+1) := Nat.add_le_add_right (mono i) _
        _ ≤ 2^(i+1) + 2^(i+1) := Nat.add_le_add ih ih
        _ = 2^((i+1)+1) := (Nat.mul_two _).symm.trans (Nat.pow_succ 2 (i+1)).symm

theorem shift_lt_next {f : Nat → Nat}
    (mono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (rec : ∀ n, f (n+2) = f n + f (n+1))
    (double : ∀ n, f (2*n+1) = f (n+1)^2 + f n^2)
    (pos : ∀ n, 0 < f (n+1))
    {s t u : Nat} (ht : 2*t+1 ≤ s) (hs : s+2 ≤ u) : f s + f t^2 < f u := by
  have h1 := double t
  have h2 : 0 < f (t+1)^2 := Nat.pow_pos (pos t)
  have h3 := mono ht
  have h4 : f s ≤ f (s+1) := mono (Nat.le_succ s)
  have h5 := mono hs
  have h6 := rec s
  omega

theorem equal_pair_of_separated_shifts {f : Nat → Nat}
    (gap : ∀ {s t u}, 2*t+1 ≤ s → s+2 ≤ u → f s+f t^2 < f u)
    (strict : ∀ {a b}, 2 ≤ a → a < b → f a < f b)
    {s t u v : Nat} (hst : 2*t+1 ≤ s) (huv : 2*v+1 ≤ u)
    (hsu : s=u ∨ s+2≤u ∨ u+2≤s) (ht : 2≤t) (hv : 2≤v)
    (heq : f s+f t^2=f u+f v^2) : s=u ∧ t=v := by
  rcases hsu with rfl | h | h
  · refine ⟨rfl,?_⟩
    have he : f t^2 = f v^2 := Nat.add_left_cancel heq
    have hf := (Nat.pow_left_inj (by decide : 2≠0)).mp he
    rcases Nat.lt_trichotomy t v with h | h | h
    · have hh := strict ht h; omega
    · exact h
    · have hh := strict hv h; omega
  · have hx := gap hst h; omega
  · have hx := gap huv h; omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.odd_at_three_mul_add_one
#print axioms A154258.Multiplicity.Core.le_two_pow
#print axioms A154258.Multiplicity.Core.shift_lt_next
#print axioms A154258.Multiplicity.Core.equal_pair_of_separated_shifts
