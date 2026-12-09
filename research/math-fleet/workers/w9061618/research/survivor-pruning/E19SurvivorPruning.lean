import Init.Data.List.Lemmas
import Init.Omega

namespace E19SurvivorPruning

/-- Colors are numbered from zero. Adjacency may be specialized to intersecting masks. -/
def Proper (adj : Nat → Nat → Prop) (rows : List Nat) (paint : Nat → Nat) (k : Nat) : Prop :=
  (∀ x ∈ rows, paint x < k) ∧
  (∀ x ∈ rows, ∀ y ∈ rows, x ≠ y → adj x y → paint x ≠ paint y)

def Colorable (adj : Nat → Nat → Prop) (rows : List Nat) (k : Nat) : Prop :=
  ∃ paint, Proper adj rows paint k

theorem weaken {adj rows k K} (h : Colorable adj rows k) (le : k ≤ K) : Colorable adj rows K := by
  obtain ⟨paint, bound, proper⟩ := h
  exact ⟨paint,fun x hx => Nat.lt_of_lt_of_le (bound x hx) le,proper⟩

/-- Any list of new lines with distinct allowed colors can be added to an
old coloring without changing the colors of old lines outside that list. -/
theorem extend_assignment {adj old future k} {base assign : Nat → Nat}
    (h : Proper adj old base k) (bounded : ∀ x ∈ future, assign x < k)
    (distinct : ∀ x ∈ future, ∀ y ∈ future, x ≠ y → assign x ≠ assign y)
    (available : ∀ x ∈ future, ∀ y ∈ old, (adj x y ∨ adj y x) → assign x ≠ base y) :
    Colorable adj (future ++ old) k := by
  let paint := fun x => if x ∈ future then assign x else base x
  refine ⟨paint, ?_, ?_⟩
  · intro x hx
    by_cases xf : x ∈ future
    · simpa [paint,xf] using bounded x xf
    · simpa [paint,xf] using h.1 x ((List.mem_append.mp hx).resolve_left xf)
  · intro x hx y hy ne edge
    by_cases xf : x ∈ future
    · by_cases yf : y ∈ future
      · simpa [paint,xf,yf] using distinct x xf y yf ne
      · have yo := (List.mem_append.mp hy).resolve_left yf
        simpa [paint,xf,yf] using available x xf y yo (Or.inl edge)
    · have xo := (List.mem_append.mp hx).resolve_left xf
      by_cases yf : y ∈ future
      · simpa [paint,xf,yf] using (available y yf x xo (Or.inr edge)).symm
      · have yo := (List.mem_append.mp hy).resolve_left yf
        simpa [paint,xf,yf] using h.2 x xo y yo ne edge

theorem one_new_color {adj rows k} (h : Colorable adj rows k) (m : Nat) :
    Colorable adj (m :: rows) (k + 1) := by
  obtain ⟨base, oldBound, oldProper⟩ := h
  have raised : Proper adj rows base (k + 1) :=
    ⟨fun x hx => Nat.lt_trans (oldBound x hx) (Nat.lt_succ_self _),oldProper⟩
  have extended := extend_assignment (future := [m]) (assign := fun _ => k) raised
    (fun _ _ => Nat.lt_succ_self k)
    (by intro x hx y hy ne; have ex := List.mem_singleton.mp hx
        have ey := List.mem_singleton.mp hy; exact False.elim (ne (ex.trans ey.symm)))
    (fun _ _ y hy _ => Nat.ne_of_gt (oldBound y hy))
  simpa only [List.cons_append,List.nil_append] using extended

theorem subtree {adj old k} (base : Colorable adj old k) (future : List Nat) :
    Colorable adj (future ++ old) (k + future.length) := by
  induction future with
  | nil => simpa using base
  | cons m rest ih =>
    simpa [Nat.add_assoc] using one_new_color ih m

theorem safe_capacity {adj old k cap} (base : Colorable adj old k) (future : List Nat)
    (maximum : future.length ≤ cap) (room : k + cap ≤ 5) : Colorable adj (future ++ old) 5 :=
  weaken (subtree base future) (by omega)

theorem cost_floor (charge : Nat → Nat) (future : List Nat) (floor : Nat)
    (lower : ∀ m ∈ future, floor ≤ charge m) :
    future.length * floor ≤ (future.map charge).sum := by
  induction future with
  | nil => simp
  | cons m rest ih =>
    have first := lower m List.mem_cons_self
    have tail := ih (fun x hx => lower x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]
    omega

theorem room_of_loss (charge : Nat → Nat) (future : List Nat) (floor spent : Nat)
    (positive : 0 < floor) (lower : ∀ m ∈ future, floor ≤ charge m)
    (budget : spent + (future.map charge).sum ≤ 23) :
    future.length ≤ (23 - spent) / floor := by
  apply (Nat.le_div_iff_mul_le positive).mpr
  have h := cost_floor charge future floor lower
  omega

theorem subtree_of_loss {adj old k} (base : Colorable adj old k) (future : List Nat)
    (charge : Nat → Nat) (floor spent : Nat) (positive : 0 < floor)
    (lower : ∀ m ∈ future, floor ≤ charge m) (budget : spent + (future.map charge).sum ≤ 23)
    (slack : k + (23 - spent) / floor ≤ 5) : Colorable adj (future ++ old) 5 :=
  safe_capacity base future (room_of_loss charge future floor spent positive lower budget) slack

end E19SurvivorPruning
#print axioms E19SurvivorPruning.weaken
#print axioms E19SurvivorPruning.extend_assignment
#print axioms E19SurvivorPruning.one_new_color
#print axioms E19SurvivorPruning.subtree
#print axioms E19SurvivorPruning.safe_capacity
#print axioms E19SurvivorPruning.cost_floor
#print axioms E19SurvivorPruning.room_of_loss
#print axioms E19SurvivorPruning.subtree_of_loss
