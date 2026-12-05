prelude
import BinaryScales

namespace Erdos77BinaryScale

private def extra (i : Nat) : Nat := if 3 ≤ i then 2 else 0

private def ordered (i j : Nat) : Nat :=
  if i ≤ 1 then i else max j (min (size i + extra i) (size j))

/-- A symmetric monotone array extending the explicitly oscillating diagonal. -/
def cap (i j : Nat) : Nat := ordered (min i j) (max i j)

private theorem size_mono {i j : Nat} (h : i ≤ j) : size i ≤ size j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (size_step _).1

private theorem two_pow_grows {m : Nat} (h : 3 ≤ m) : 2*m+1 ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · have p := ih hm
      rw [Nat.pow_succ]
      omega
    · have e : m=2 := by omega
      subst m
      decide

theorem index_le_size (n : Nat) : n ≤ size n := by
  by_cases hn : n ≤ 4
  · have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases h with h|h|h|h|h <;> subst n <;> decide
  · have he := (exponent_bounds n).1
    have q := two_pow_grows (m := exponent n) (by omega)
    unfold size
    omega

theorem cap_symm (i j : Nat) : cap i j = cap j i := by
  simp only [cap, Nat.min_comm i j, Nat.max_comm i j]

private theorem ordered_cap {i j : Nat} (h : i ≤ j) : cap i j = ordered i j := by
  simp only [cap, Nat.min_eq_left h, Nat.max_eq_right h]

private theorem ordered_mono {i j k l : Nat} (hij : i ≤ j) (hik : i ≤ k)
    (hjl : j ≤ l) : ordered i j ≤ ordered k l := by
  have hk := size_mono hik
  have hl := size_mono hjl
  unfold ordered extra
  repeat' split
  all_goals omega

theorem cap_mono {i j k l : Nat} (hi : i ≤ k) (hj : j ≤ l) : cap i j ≤ cap k l := by
  apply ordered_mono <;> omega

theorem cap_boundary_one {l : Nat} (h : 1 ≤ l) : cap 1 l = 1 := by
  rw [ordered_cap h]
  rfl

theorem cap_boundary_two {l : Nat} (h : 2 ≤ l) : cap 2 l = l := by
  rw [ordered_cap h]
  have h2 : size 2 = 2 := by decide
  simp only [ordered, extra, h2, if_neg (by decide : ¬2 ≤ 1), if_neg (by decide : ¬3 ≤ 2)]
  omega

theorem cap_diagonal {k : Nat} (h : 2 ≤ k) : cap k k = size k := by
  rw [ordered_cap (Nat.le_refl _)]
  have q := index_le_size k
  unfold ordered
  split <;> omega

private theorem cap_sandwich {i j : Nat} (hi : 2 ≤ i) (hij : i ≤ j) :
    max j (size i) ≤ cap i j ∧ cap i j ≤ max j (size i+2) := by
  have hq := size_mono hij
  rw [ordered_cap hij]
  unfold ordered extra
  rw [if_neg (show ¬ i ≤ 1 by omega)]
  split <;> omega

private theorem ordered_step (i j : Nat) (hi : 2 ≤ i) (hij : i ≤ j) :
    cap (i+1) (j+1) ≤ cap i (j+1) + cap (i+1) j := by
  by_cases e : i=j
  · subst j
    have h := cap_sandwich hi (show i ≤ i+1 by omega)
    have q := (size_step i).2
    rw [cap_diagonal (by omega), cap_symm (i+1) i]
    omega
  · have htop := (cap_sandwich (i := i+1) (j := j+1) (by omega) (by omega)).2
    have hleft := (cap_sandwich (i := i) (j := j+1) hi (by omega)).1
    have hright := (cap_sandwich (i := i+1) (j := j) (by omega) (by omega)).1
    omega

/-- The candidate capacities satisfy the usual two-predecessor Ramsey upper recursion. -/
theorem cap_erdos_szekeres (i j : Nat) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    cap (i+1) (j+1) ≤ cap i (j+1) + cap (i+1) j := by
  by_cases h : i ≤ j
  · exact ordered_step i j hi h
  · have p := ordered_step j i hj (by omega)
    rw [cap_symm (j+1) (i+1), cap_symm j (i+1), cap_symm (j+1) i] at p
    omega

/-- At all diagonal orders at least five, both predecessor capacities accommodate
the actual half-degree and quarter-codegree bounds, with the required strict margin. -/
theorem diagonal_capacity_margins (k : Nat) (hk : 5 ≤ k) :
    size k+2 ≤ 2*cap (k-1) k ∧ size k+4 ≤ 4*cap (k-2) k := by
  have i1 : k-1+1=k := by omega
  have i2 : k-2+1=k-1 := by omega
  have h1 := (size_step (k-1)).2
  have h2 := (size_step (k-2)).2
  rw [i1] at h1
  rw [i2] at h2
  have lb := index_le_size k
  rw [ordered_cap (show k-1 ≤ k by omega), ordered_cap (show k-2 ≤ k by omega)]
  unfold ordered extra
  simp only [if_neg (show ¬k-1 ≤ 1 by omega), if_neg (show ¬k-2 ≤ 1 by omega),
    if_pos (show 3 ≤ k-1 by omega), if_pos (show 3 ≤ k-2 by omega)]
  omega

end Erdos77BinaryScale

#print axioms Erdos77BinaryScale.index_le_size
#print axioms Erdos77BinaryScale.cap_symm
#print axioms Erdos77BinaryScale.cap_mono
#print axioms Erdos77BinaryScale.cap_boundary_one
#print axioms Erdos77BinaryScale.cap_boundary_two
#print axioms Erdos77BinaryScale.cap_diagonal
#print axioms Erdos77BinaryScale.cap_erdos_szekeres
#print axioms Erdos77BinaryScale.diagonal_capacity_margins
