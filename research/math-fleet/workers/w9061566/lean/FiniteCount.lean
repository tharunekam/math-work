import Init

namespace Erdos28.FiniteCount

private def totals (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => totals f n + f n

private theorem addTotals (m : Nat) (f g : Nat → Nat) :
    totals (fun j => f j + g j) m = totals f m + totals g m := by
  induction m with
  | zero => rfl
  | succ n ih => simp only [totals, ih]; omega

private theorem indicator (a m : Nat) :
    totals (fun j => if a = j then 1 else 0) m = if a < m then 1 else 0 := by
  induction m with
  | zero => simp [totals]
  | succ n ih =>
    simp only [totals, ih]
    split <;> split <;> split <;> omega

private theorem countTotal (l : List Nat) (m : Nat) (bound : ∀ a ∈ l, a < m) :
    totals (fun j => l.count j) m = l.length := by
  induction l with
  | nil =>
    induction m with
    | zero => rfl
    | succ n ih => simpa [totals] using ih (by simp)
  | cons a l ih =>
    have ha := bound a (by simp)
    have ht := ih (fun x hx => bound x (by simp [hx]))
    have shape : (fun j => (a :: l).count j) =
        fun j => l.count j + if a = j then 1 else 0 := by
      funext j
      by_cases h : a = j <;> simp [h]
    rw [shape, addTotals, ht, indicator, if_pos ha, List.length_cons]

private theorem totals_le {m p : Nat} (f : Nat → Nat) (h : ∀ j, f j ≤ p) :
    totals f m ≤ m * p := by
  induction m with
  | zero => simp [totals]
  | succ n ih => simpa only [totals, Nat.succ_mul] using Nat.add_le_add ih (h n)

/-- A finite histogram with all indices below m has mean at most its peak. -/
theorem histogram (l : List Nat) (m p : Nat)
    (bound : ∀ a ∈ l, a < m) (peak : ∀ j, l.count j ≤ p) : l.length ≤ m*p := by
  rw [← countTotal l m bound]
  exact totals_le _ peak

def sums (l r : List Nat) := l.flatMap fun x => r.map fun y => x+y

private theorem length_sums (l r : List Nat) : (sums l r).length = l.length*r.length := by
  induction l with
  | nil => simp [sums]
  | cons x l ih => simpa [sums, Nat.succ_mul, Nat.add_comm] using congrArg (r.length + ·) ih

theorem localCounting (l : List Nat) {B p : Nat} (h : ∀ x ∈ l, x < B)
    (cap : ∀ j, (sums l l).count j ≤ p) : l.length*l.length ≤ (2*B-1)*p := by
  rw [← length_sums]
  apply histogram _ _ _ _ cap
  intro s hs
  obtain ⟨u, hu, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
  have := h u hu
  have := h v hv
  omega

#print axioms localCounting
end Erdos28.FiniteCount
