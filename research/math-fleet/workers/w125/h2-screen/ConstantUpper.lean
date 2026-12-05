import Lean.Elab.Tactic.Omega

namespace A087597.W125

def SquarePair (X Y : Nat) : Prop :=
  (∃ a b : Nat, X = 2 * (a*a) ∧ Y = 2 * (b*b)) ∨
  (∃ a b : Nat, X = 5 * (a*a) ∧ Y = 5 * (b*b))

private theorem stripTwo {q a : Nat} (h : 10*q = 2*(a*a)) : ∃ u, q = 5*(u*u) := by
  have h5 : (a*a) % 5 = 0 := by omega
  rw [Nat.mul_mod] at h5
  have test : ∀ r : Fin 5, r.val*r.val % 5 = 0 → r.val = 0 := by decide
  have hz : a % 5 = 0 := test ⟨a%5, Nat.mod_lt _ (by decide)⟩ h5
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hz
  have e : a*a = 25*(u*u) := by rw [hu]; change (5*u)*(5*u) = (5*5)*(u*u); ac_rfl
  exact ⟨u, by omega⟩

private theorem stripFive {q a : Nat} (h : 10*q = 5*(a*a)) : ∃ u, q = 2*(u*u) := by
  have h2 : (a*a) % 2 = 0 := by omega
  rw [Nat.mul_mod] at h2
  have test : ∀ r : Fin 2, r.val*r.val % 2 = 0 → r.val = 0 := by decide
  have hz : a % 2 = 0 := test ⟨a%2, Nat.mod_lt _ (by decide)⟩ h2
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hz
  have e : a*a = 4*(u*u) := by rw [hu]; change (2*u)*(2*u) = (2*2)*(u*u); ac_rfl
  exact ⟨u, by omega⟩

/-- Dividing both endpoints by ten interchanges their common square classes 2 and 5. -/
theorem SquarePair.stripTen {x y : Nat} : SquarePair (10*x) (10*y) → SquarePair x y := by
  intro pair
  rcases pair with ⟨a,b,hx,hy⟩ | ⟨a,b,hx,hy⟩
  · obtain ⟨u,hu⟩ := stripTwo hx
    obtain ⟨v,hv⟩ := stripTwo hy
    exact Or.inr ⟨u,v,hu,hv⟩
  · obtain ⟨u,hu⟩ := stripFive hx
    obtain ⟨v,hv⟩ := stripFive hy
    exact Or.inl ⟨u,v,hu,hv⟩

private theorem equalDigits (t b : Fin 10)
    (h : (((9*t.val + b.val)%5 = 0) ∧ ((t.val-b.val)+(b.val-t.val))%2 = 0) ∨
         (((9*t.val + b.val)%2 = 0) ∧ ((t.val-b.val)+(b.val-t.val))%5 = 0)) :
    t.val = b.val := by
  revert h b t
  decide

/-- A constant recurring upper digit is incompatible with positive simultaneous square endpoints.
The decimal transition hypotheses suffice, so this lemma can be applied to the canonical A040115. -/
theorem constant_upper_descent (h : Nat) (delta : Nat → Nat)
    (hs : ∀ n, n < 10 → delta n = 0)
    (ha : ∀ n, 10 ≤ n → delta n = 10 * delta (n/10) + ((n/10%10 - n%10) + (n%10 - n/10%10)))
    (roots : SquarePair (9*h + h%10) (delta h)) : delta h = 0 := by
  induction h using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 10
    · exact hs n small
    have hn : 10 ≤ n := by omega
    have step := ha n hn
    let t : Fin 10 := ⟨n/10%10, Nat.mod_lt _ (by decide)⟩
    let b : Fin 10 := ⟨n%10, Nat.mod_lt _ (by decide)⟩
    have old : 9*n + n%10 = 10 * (9*(n/10) + n%10) := by omega
    rcases roots with ⟨a,w,hx,hy⟩ | ⟨a,w,hx,hy⟩
    · obtain ⟨u,hu⟩ := stripTwo (old.symm.trans hx)
      have eq := equalDigits t b (Or.inl ⟨by dsimp [t,b]; omega, by dsimp [t,b]; omega⟩)
      change n/10%10 = n%10 at eq
      simp only [eq, Nat.sub_self, Nat.add_zero] at step
      obtain ⟨v,hv⟩ := stripTwo (step.symm.trans hy)
      have smaller : SquarePair (9*(n/10) + n/10%10) (delta (n/10)) := Or.inr ⟨u,v,by simpa only [eq] using hu,hv⟩
      have hz := ih (n/10) (Nat.div_lt_self (show 0 < n from Nat.lt_of_lt_of_le (by decide : 0 < 10) hn) (by decide)) smaller
      rw [step, hz]
    · obtain ⟨u,hu⟩ := stripFive (old.symm.trans hx)
      have eq := equalDigits t b (Or.inr ⟨by dsimp [t,b]; omega, by dsimp [t,b]; omega⟩)
      change n/10%10 = n%10 at eq
      simp only [eq, Nat.sub_self, Nat.add_zero] at step
      obtain ⟨v,hv⟩ := stripFive (step.symm.trans hy)
      have smaller : SquarePair (9*(n/10) + n/10%10) (delta (n/10)) := Or.inl ⟨u,v,by simpa only [eq] using hu,hv⟩
      have hz := ih (n/10) (Nat.div_lt_self (show 0 < n from Nat.lt_of_lt_of_le (by decide : 0 < 10) hn) (by decide)) smaller
      rw [step, hz]

#print axioms SquarePair.stripTen
#print axioms constant_upper_descent
end A087597.W125
