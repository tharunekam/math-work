import Std

namespace Erdos552.PolarDeletion

variable {V : Type}

/-- Removing a set that meets a row in at most one point costs at most one entry. -/
private theorem loseAtMostOne (row : List V) (removed : V → Bool)
    (nodup : row.Nodup)
    (one : ∀ x ∈ row, removed x = true → ∀ y ∈ row, removed y = true → x = y) :
    row.length ≤ (row.filter (fun x => !removed x)).length + 1 := by
  induction row with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nodup
    cases h : removed a with
    | false =>
      have small := ih ht (fun x hx hr y hy hs =>
        one x (List.mem_cons_of_mem _ hx) hr y (List.mem_cons_of_mem _ hy) hs)
      simpa [List.filter_cons, h] using Nat.succ_le_succ small
    | true =>
      have keep : xs.filter (fun x => !removed x) = xs := by
        apply List.filter_eq_self.mpr
        intro x hx
        cases bad : removed x with
        | false => rfl
        | true =>
          have eq := one a (by simp) h x (List.mem_cons_of_mem _ hx) bad
          exact False.elim (ha (eq ▸ hx))
      simp [h, keep]

variable [DecidableEq V]

/-- Rows may include their own vertex. The loop is erased along with the deleted points. -/
def neighbors (row : V → List V) (deleted : V → Bool) (v : V) : List V :=
  ((row v).filter (fun x => !deleted x)).filter (fun x => decide (x ≠ v))

/-- On deleting points from the row of a deleted pole, a surviving vertex loses at most
one incident point to deletion and at most one more to removal of its loop. -/
theorem degree_after_deletion (row : V → List V) (deleted : V → Bool) (pole v : V)
    (rows_nodup : ∀ u, (row u).Nodup)
    (row_intersection : ∀ a b, a ≠ b →
      ∀ x ∈ row a, x ∈ row b → ∀ y ∈ row a, y ∈ row b → x = y)
    (within_pole : ∀ x, deleted x = true → x ∈ row pole)
    (pole_deleted : deleted pole = true) (survives : deleted v = false) :
    (row v).length ≤ (neighbors row deleted v).length + 2 := by
  have distinct : v ≠ pole := by
    intro eq
    simp [eq, pole_deleted] at survives
  have first := loseAtMostOne (row v) deleted (rows_nodup v)
    (fun x hx dx y hy dy =>
      row_intersection v pole distinct x hx (within_pole x dx) y hy (within_pole y dy))
  let retained := (row v).filter (fun x => !deleted x)
  have unique_self : ∀ x ∈ retained, decide (x = v) = true →
      ∀ y ∈ retained, decide (y = v) = true → x = y := by
    intro x _ hx y _ hy
    exact (of_decide_eq_true hx).trans (of_decide_eq_true hy).symm
  have second := loseAtMostOne retained (fun x => decide (x = v))
    ((rows_nodup v).sublist List.filter_sublist) unique_self
  have combined : (row v).length ≤
      (retained.filter (fun x => !(decide (x = v)))).length + 2 := by
    change (row v).length ≤ retained.length + 1 at first
    omega
  simpa [neighbors, retained] using combined

/-- If the pole lies in its own row, choose any positive deletion size up to the
row length. For rows of size at least q+1 this gives degree at least q−1. -/
theorem prescribed_deletion (row : V → List V) (pole : V) (t q : Nat)
    (rows_nodup : ∀ u, (row u).Nodup)
    (row_intersection : ∀ a b, a ≠ b →
      ∀ x ∈ row a, x ∈ row b → ∀ y ∈ row a, y ∈ row b → x = y)
    (absolute : pole ∈ row pole) (size : t + 1 ≤ (row pole).length)
    (large_rows : ∀ v, q + 1 ≤ (row v).length) :
    ∃ removed : List V, removed.length = t + 1 ∧ removed.Nodup ∧
      (∀ x ∈ removed, x ∈ row pole) ∧
      ∀ v, v ∉ removed → q - 1 ≤ (neighbors row (fun x => decide (x ∈ removed)) v).length := by
  let tail := ((row pole).erase pole).take t
  let removed := pole :: tail
  have room : t ≤ ((row pole).erase pole).length := by
    rw [List.length_erase_of_mem absolute]
    omega
  have within : ∀ x ∈ removed, x ∈ row pole := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absolute
    · exact List.mem_of_mem_erase (List.mem_of_mem_take hx)
  refine ⟨removed, ?_, ?_, within, ?_⟩
  · simp [removed, tail, List.length_take, Nat.min_eq_left room]
  · apply List.nodup_cons.mpr
    exact ⟨fun h => (rows_nodup pole).not_mem_erase (List.mem_of_mem_take h),
      ((rows_nodup pole).erase pole).sublist (List.take_sublist _ _)⟩
  · intro v hv
    have bound := degree_after_deletion row (fun x => decide (x ∈ removed)) pole v
      rows_nodup row_intersection (fun x hx => within x (of_decide_eq_true hx))
      (by simp [removed]) (by simpa using hv)
    have lower := large_rows v
    omega

/-- Distinct vertices of a loopless graph with symmetric incidence rows have at most
one common surviving neighbor. In particular there cannot be a four-cycle. -/
theorem no_four_cycle (row : V → List V) (deleted : V → Bool)
    (symmetric : ∀ a b, a ∈ row b → b ∈ row a)
    (row_intersection : ∀ a b, a ≠ b →
      ∀ x ∈ row a, x ∈ row b → ∀ y ∈ row a, y ∈ row b → x = y)
    {a b c d : V} (opposite : a ≠ c) (other_opposite : b ≠ d)
    (ab : b ∈ neighbors row deleted a) (bc : c ∈ neighbors row deleted b)
    (cd : d ∈ neighbors row deleted c) (da : a ∈ neighbors row deleted d) : False := by
  have incident : ∀ {u w : V}, w ∈ neighbors row deleted u → w ∈ row u := by
    intro u w h
    exact (List.mem_filter.mp (List.mem_filter.mp h).1).1
  exact other_opposite (row_intersection a c opposite b (incident ab)
    (symmetric c b (incident bc)) d (symmetric a d (incident da)) (incident cd))

#print axioms prescribed_deletion
#print axioms degree_after_deletion
#print axioms no_four_cycle
end Erdos552.PolarDeletion
