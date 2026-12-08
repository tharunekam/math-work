import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.AxisObstruction

def gap (p : ℕ) : ℕ := (p-1849)+(1849-p)

def Axis (d : ℕ) : Prop := ∃ i j : ℕ, 1 < j ∧ j < i ∧
  (Nat.fib i = Nat.fib j+d ∨ Nat.fib i^2 = Nat.fib j^2+d)

def SmallAxis (d : ℕ) : Prop := ∃ i j : Fin 20, 1 < j.val ∧ j.val < i.val ∧
  (Nat.fib i.val = Nat.fib j.val+d ∨ Nat.fib i.val^2 = Nat.fib j.val^2+d)

instance (d : ℕ) : Decidable (SmallAxis d) := by
  unfold SmallAxis
  infer_instance

theorem indices_below_twenty {d i j : ℕ} (hd : d ≤ 1860) (hj : 1 < j) (hji : j < i)
    (eqn : Nat.fib i=Nat.fib j+d ∨ Nat.fib i^2=Nat.fib j^2+d) : i < 20 := by
  by_contra! big
  obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  have lk := Nat.fib_mono (show 18 ≤ k by omega)
  have start : Nat.fib 18=2584 := by decide +kernel
  have next := Nat.fib_mono (show j ≤ k+1 by omega)
  have step := Nat.fib_add_two (n := k)
  have far : Nat.fib j + 2584 ≤ Nat.fib (k+2) := by omega
  rcases eqn with eqn|eqn
  · omega
  · have large := Nat.pow_le_pow_left far 2
    nlinarith [Nat.zero_le (Nat.fib j)]

theorem bounded_axis {d : ℕ} (hd : d ≤ 1860) : Axis d → SmallAxis d := by
  rintro ⟨i,j,hj,hji,eqn⟩
  have ib := indices_below_twenty hd hj hji eqn
  exact ⟨⟨i,ib⟩,⟨j,by omega⟩,hj,hji,eqn⟩

def candidate : Fin 10 → ℕ := ![1801,1783,1741,1657,1249,809,701,691,683,199]

private theorem exhaustive : ∀ s : Fin 18, ∀ t : Fin 10,
    1 < s.val → 1 < t.val → (Nat.fib s.val%2=1 ∨ Nat.fib t.val%2=1) →
    let p := 1860-(Nat.fib s.val+Nat.fib t.val^2)
    3 ≤ p → p.Prime → p%2=1 → ∃ k : Fin 10, p=candidate k := by decide +kernel

private theorem candidates_have_no_axis : ∀ k : Fin 10, ¬SmallAxis (gap (candidate k)) := by
  decide +kernel

theorem every_prime_requires_nonaxis {p s t : ℕ}
    (prime : p.Prime) (big : 3 ≤ p) (odd : p%2=1)
    (hs : 1 < s) (ht : 1 < t) (eligible : Nat.fib s%2=1 ∨ Nat.fib t%2=1)
    (eqn : p+Nat.fib s+Nat.fib t^2=1860) : ¬Axis (gap p) := by
  have bs : s < 18 := by
    by_contra! bad
    have mono := Nat.fib_mono bad
    have v : Nat.fib 18=2584 := by decide +kernel
    omega
  have bt : t < 10 := by
    by_contra! bad
    have mono := Nat.pow_le_pow_left (Nat.fib_mono bad) 2
    have v : Nat.fib 10^2=3025 := by decide +kernel
    omega
  have ep : 1860-(Nat.fib s+Nat.fib t^2)=p := by omega
  have out := exhaustive ⟨s,bs⟩ ⟨t,bt⟩ hs ht eligible
  change 3 ≤ 1860-(Nat.fib s+Nat.fib t^2) → (1860-(Nat.fib s+Nat.fib t^2)).Prime →
    (1860-(Nat.fib s+Nat.fib t^2))%2=1 → ∃ k : Fin 10, 1860-(Nat.fib s+Nat.fib t^2)=candidate k at out
  rw [ep] at out
  obtain ⟨k,hk⟩ := out big prime odd
  intro axis
  have bound : gap p ≤ 1860 := by unfold gap; omega
  have hsmall := bounded_axis bound axis
  rw [hk] at hsmall
  exact candidates_have_no_axis k hsmall

theorem original_and_genuine_witness :
    Nat.Prime 43 ∧ 43^2+Nat.fib 3+Nat.fib 4^2=1860 ∧
    450 < 1860 ∧ 1860 < (43+1)^2 ∧ Nat.fib 4%2=1 ∧
    Nat.Prime 1801 ∧ 1801%2=1 ∧ 1801≠43^2 ∧
    Nat.fib 10%2=1 ∧ 1801+Nat.fib 10+Nat.fib 3^2=1860 := by decide +kernel

#print axioms indices_below_twenty
#print axioms every_prime_requires_nonaxis
#print axioms original_and_genuine_witness
end A154258.AxisObstruction
