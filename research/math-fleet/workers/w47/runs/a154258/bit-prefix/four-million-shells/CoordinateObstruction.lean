import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.CoordinateObstruction

def Eligible (n p s t : Nat) : Prop :=
  p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
    p + Nat.fib s + (Nat.fib t)^2 = n

def listed (p s t : Nat) : Prop :=
  (p=136841 ∧ s=11 ∧ t=2) ∨ (p=133673 ∧ s=13 ∧ t=10) ∨ (p=132749 ∧ s=19 ∧ t=2)

instance (p s t : Nat) : Decidable (listed p s t) := by unfold listed; infer_instance

private theorem finite_fiber : ∀ s : Fin 27, ∀ t : Fin 14,
    let p := 136931 - (Nat.fib s.val + (Nat.fib t.val)^2)
    1 < s.val → 1 < t.val → (Odd (Nat.fib s.val) ∨ Odd (Nat.fib t.val)) →
    p.Prime → Odd p → listed p s.val t.val := by decide +kernel

theorem exact_fiber_136931 (p s t : Nat) : Eligible 136931 p s t ↔ listed p s t := by
  constructor
  · rintro ⟨hp,ho,hs,ht,par,eq⟩
    have sb : s < 27 := by
      by_contra! big
      have bound : 196418 ≤ Nat.fib s := Nat.fib_mono big
      omega
    have tb : t < 14 := by
      by_contra! big
      have bound : 377 ≤ Nat.fib t := Nat.fib_mono big
      have sq := Nat.pow_le_pow_left bound 2
      omega
    have pe : 136931 - (Nat.fib s + (Nat.fib t)^2) = p := by omega
    have h := finite_fiber ⟨s,sb⟩ ⟨t,tb⟩
    change 1 < s → 1 < t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
      (136931-(Nat.fib s+(Nat.fib t)^2)).Prime → Odd (136931-(Nat.fib s+(Nat.fib t)^2)) →
      listed (136931-(Nat.fib s+(Nat.fib t)^2)) s t at h
    rw [pe] at h
    exact h hs ht par hp ho
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
      unfold Eligible <;> decide +kernel

theorem obstruction_to_three_squared_indices {p q r a b c i j k : Nat}
    (x : Eligible 136931 p a i) (y : Eligible 136931 q b j) (z : Eligible 136931 r c k) :
    i=j ∨ i=k ∨ j=k := by
  have f : ∀ {p s t}, Eligible 136931 p s t → t=2 ∨ t=10 := by
    intro p s t h
    rcases (exact_fiber_136931 p s t).mp h with h|h|h
    · exact Or.inl h.2.2
    · exact Or.inr h.2.2
    · exact Or.inl h.2.2
  rcases f x with h|h <;> rcases f y with h'|h' <;> rcases f z with h''|h'' <;> omega

#print axioms exact_fiber_136931
#print axioms obstruction_to_three_squared_indices
end A154258.CoordinateObstruction
