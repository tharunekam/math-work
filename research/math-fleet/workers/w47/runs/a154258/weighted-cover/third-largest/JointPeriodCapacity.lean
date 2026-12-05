prelude
import JointPeriodBound
import Init.Data.List.Nat.Sum

namespace A154258.PeriodBound

private theorem weighted_sum_bound (k M : Nat) (weight : Nat → Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, k * weight p ≤ M) :
    k * (ps.map weight).sum ≤ ps.length * M := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    change k * (weight p + (ps.map weight).sum) ≤ (ps.length + 1) * M
    rw [Nat.mul_add, Nat.succ_mul]
    omega

/-- Counting one full common orbit: period q has at most b classes, each of
size N/q. The bound does not require disjoint classes or divisibility. -/
theorem short_period_of_capacity {b N : Nat} (hN : 0 < N) (ps : List Nat)
    (period : Nat → Nat) (hpos : ∀ p ∈ ps, 0 < period p)
    (hcover : N ≤ (ps.map (fun p => b * (N / period p))).sum) :
    ∃ p ∈ ps, 0 < period p ∧ period p ≤ b * ps.length := by
  by_cases hit : ∃ p ∈ ps, 0 < period p ∧ period p ≤ b * ps.length
  · exact hit
  · have each (p : Nat) (hp : p ∈ ps) : ps.length * (b * (N / period p)) ≤ N-1 := by
      have hq := hpos p hp
      have large : b * ps.length < period p := by
        by_cases e : period p ≤ b * ps.length
        · exact False.elim (hit ⟨p, hp, hq, e⟩)
        · omega
      by_cases hz : N / period p = 0
      · simp [hz]
      · have hdivpos : 0 < N / period p := Nat.pos_of_ne_zero hz
        have hstrict := Nat.mul_lt_mul_of_pos_right large hdivpos
        have hcap := Nat.mul_div_le N (period p)
        rw [← Nat.mul_assoc, Nat.mul_comm ps.length b]
        omega
    have support : 0 < ps.length := by
      cases ps with
      | nil => simp at hcover; omega
      | cons p ps => simp
    have upper := weighted_sum_bound ps.length (N-1) _ ps each
    have lower := Nat.mul_le_mul_left ps.length hcover
    have smaller := Nat.mul_lt_mul_of_pos_left (show N-1 < N by omega) support
    omega

/-- For each preserved sublist there is a positive common-orbit scale whose
entire population can be accounted for by the remaining fibers. -/
def HasFiberCapacity (b stride : Nat) (periods : List Nat) : Prop :=
  ∀ chosen todo : List Nat, (chosen ++ todo).Perm periods → todo ≠ [] →
    ∃ N : Nat, 0 < N ∧
      N ≤ (todo.map (fun p => b * (N / (p / Nat.gcd (joint stride chosen) p)))).sum

theorem joint_bounds_of_capacity {b stride : Nat} {periods : List Nat}
    (pos : ∀ p ∈ periods, 0 < p) (hc : HasFiberCapacity b stride periods) :
    joint stride periods ≤ stride * growth b periods.length ∧
    joint stride periods ∣ stride * universal b periods.length := by
  apply joint_bounds
  intro chosen todo hp hn
  obtain ⟨N, hN, hcover⟩ := hc chosen todo hp hn
  apply short_period_of_capacity hN todo (fun p => p / Nat.gcd (joint stride chosen) p) _ hcover
  intro p hm
  have hmem : p ∈ chosen ++ todo := List.mem_append_right chosen hm
  have hpos := pos p (hp.mem_iff.mp hmem)
  have hrestore := Nat.div_mul_cancel (Nat.gcd_dvd_right (joint stride chosen) p)
  by_cases e : p / Nat.gcd (joint stride chosen) p = 0
  · rw [e, Nat.zero_mul] at hrestore
    omega
  · exact Nat.pos_of_ne_zero e

#print axioms short_period_of_capacity
#print axioms joint_bounds_of_capacity

end A154258.PeriodBound
