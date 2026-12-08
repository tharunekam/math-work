import Mathlib

set_option maxRecDepth 100000
namespace A154258.FourShell

structure Entry where
  p : ℕ
  s : ℕ
  t : ℕ
deriving DecidableEq

def Valid (m n i j : ℕ) (w : Entry) : Prop :=
  w.p ≠ m^2 ∧ 3 ≤ w.p ∧ w.p % 2 = 1 ∧ 1 < w.s ∧ 1 < w.t ∧
  (Nat.fib w.s % 2 = 1 ∨ Nat.fib w.t % 2 = 1) ∧
  w.p + Nat.fib w.s + Nat.fib w.t^2 = n ∧
  w.s ≠ i ∧ w.s ≠ j ∧ w.t ≠ i ∧ w.t ≠ j

instance (m n i j : ℕ) (w : Entry) : Decidable (Valid m n i j w) := by
  unfold Valid
  infer_instance

def Block (m n i j : ℕ) (a b c d : Entry) : Prop :=
  [a.p,b.p,c.p,d.p].Nodup ∧ [a.s,a.t,b.s,b.t,c.s,c.t,d.s,d.t].Nodup ∧
  Valid m n i j a ∧ Valid m n i j b ∧ Valid m n i j c ∧ Valid m n i j d

instance (m n i j : ℕ) (a b c d : Entry) : Decidable (Block m n i j a b c d) := by
  unfold Block
  infer_instance

def HasFour (m n i j : ℕ) : Prop := ∃ a b c d : Entry,
  Block m n i j a b c d ∧ a.p.Prime ∧ b.p.Prime ∧ c.p.Prime ∧ d.p.Prime

private theorem odd_of_remainder {v : ℕ} (h : v%2=1) : Odd v :=
  ⟨v/2, by omega⟩

theorem one_of_four {m n i j : ℕ} (matchings : HasFour m n i j) :
    ∃ r s t : ℕ, r ≠ m^2 ∧ 3 ≤ r ∧ Odd r ∧ 1 < s ∧ 1 < t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r + Nat.fib s + Nat.fib t^2 = n ∧
      ∀ d : ℕ, 1 < d → d < r → d ∣ r → m ≤ d := by
  obtain ⟨a,b,c,d,block,prime,_,_,_⟩ := matchings
  obtain ⟨_,_,valid,_,_,_⟩ := block
  obtain ⟨ne,big,odd,hs,ht,par,eqn,_,_,_,_⟩ := valid
  refine ⟨a.p,a.s,a.t,ne,big,odd_of_remainder odd,hs,ht,
    par.imp (fun h => odd_of_remainder h) (fun h => odd_of_remainder h),eqn,?_⟩
  intro k hk hlt hdiv
  rcases prime.eq_one_or_self_of_dvd k hdiv with h|h <;> omega

end A154258.FourShell
