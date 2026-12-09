import QueueCompulsoryHold

noncomputable section
open scoped BigOperators
namespace WastlundQueueSaturatedStripping

open WastlundQueueHoldingProducts WastlundQueueCompulsoryHold

/-- Inner terms after removing the last terminal holding on a saturated row board
of size (i+2) by n at rank i+2. -/
def inner (n i : ℕ) : List Atom :=
  let k := i+2
  let old := stagePaths k n k (i+1)
  old 0 ++ push 2 [] (down 0 (rowScale k n k k) old (i+1) 1)

def lastMark (n i : ℕ) : ℝ := mark 0 0 (rowScale (i+2) n (i+2) (i+2))

theorem last_list (n i : ℕ) :
    stagePaths (i+2) n (i+2) (i+2) 0 = push 1 [lastMark n i] (inner n i) := by
  change row (i+2) ((i+2)-(i+2)) _ _ 0 = _
  rw [Nat.sub_self,row,down]
  norm_num [inner, lastMark, base]

private theorem endpoint_absorbed (n k : ℕ) (u : ℂ) :
    eval u (terminal k n k) = eval u (stagePaths k n k k 0) := by
  rw [terminal,eval_collect]
  apply Finset.sum_eq_single 0
  · intro r _ hr
    cases r with
    | zero => contradiction
    | succ r =>
      cases k with
      | zero => simp [stagePaths,eval]
      | succ k => rw [stagePaths,row,Nat.sub_self,eval_push]; simp
  · simp

theorem split_last (n i : ℕ) (u : ℂ) :
    eval u (terminal (i+2) n (i+2)) = holding (lastMark n i) u * eval u (inner n i) := by
  rw [endpoint_absorbed,last_list,eval_push]
  simp [product]

private theorem present (n i : ℕ) (p : Atom) (hp : p ∈ inner n i) :
    p.scales ≠ [] := by
  rcases List.mem_append.mp hp with ho | hd
  · obtain ⟨xs,h⟩ := stage_ends (i+2) n (i+2) i 0 p ho
    simp [h]
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
    simp

/-- The first-stage hold survives removing the terminal hold, including rank two. -/
theorem inner_ends (n i : ℕ) (p : Atom) (hp : p ∈ inner n i) :
    ends (first (i+2) n (i+2)) p := by
  let q : Atom := ⟨1*p.weight,[lastMark n i]++p.scales⟩
  have hq : q ∈ stagePaths (i+2) n (i+2) (i+2) 0 := by
    rw [last_list]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨ys,hy⟩ := stage_ends (i+2) n (i+2) (i+1) 0 q hq
  change lastMark n i :: p.scales = ys ++ [first (i+2) n (i+2)] at hy
  cases ys with
  | nil => exact False.elim (present n i p hp (List.cons.inj hy).2)
  | cons y ys => exact ⟨ys,(List.cons.inj hy).2⟩

theorem inner_control {n i : ℕ} (hn : i+2 ≤ n) (p : Atom) (hp : p ∈ inner n i) :
    admissible p ∧ p.scales.length ≤ 2*(i+2)-2 := by
  let q : Atom := ⟨1*p.weight,[lastMark n i]++p.scales⟩
  have hq : q ∈ stagePaths (i+2) n (i+2) (i+2) 0 := by
    rw [last_list]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨hg,_,hs⟩ := stages_control le_rfl hn (i+2) le_rfl 0 q hq
  refine ⟨⟨?_,fun a ha => hg.2 a (List.mem_cons_of_mem _ ha)⟩,?_⟩
  · simpa [q] using hg.1
  · change p.scales.length+1 ≤ 2*(i+2)-1 at hs
    omega

theorem lastMark_one {n i : ℕ} (hn : i+2 ≤ n) : lastMark n i = 1 := by
  have hcol : n-(i+2)+(i+2)=n := Nat.sub_add_cancel hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hi' : ((i+2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show i+2 ≠ 0 by omega)
  unfold lastMark mark base rowScale
  rw [hcol]
  field_simp [hn',hi'] <;> ring

end WastlundQueueSaturatedStripping
