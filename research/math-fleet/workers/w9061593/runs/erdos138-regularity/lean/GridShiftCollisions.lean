import GridExclusions

namespace E138Regularity.Higher

def gridColumn {n : Nat} (rows : List (Fin n)) (y : Fin n) :=
  rows.map (fun x => y-x)

def allGridShifts {n : Nat} (rows cols : List (Fin n)) :=
  cols.flatMap (gridColumn rows)

/-- A proposed next column y collides with an existing column z precisely
when y = z+x-x' for a pair of rows x,x'. -/
def forbiddenColumns {n : Nat} (rows cols : List (Fin n)) :=
  cols.flatMap (fun z => rows.flatMap (fun x => rows.map (fun x' => z+x-x')))

theorem forbidden_column_iff {n : Nat} [NeZero n] (rows cols : List (Fin n)) (y : Fin n) :
    y ∈ forbiddenColumns rows cols ↔ ∃ h ∈ gridColumn rows y, h ∈ allGridShifts rows cols := by
  constructor
  · intro mem
    obtain ⟨z,hz,hmem⟩ := List.mem_flatMap.mp mem
    obtain ⟨x,hx,hmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨x',hx',eq⟩ := List.mem_map.mp hmem
    refine ⟨y-x,List.mem_map.mpr ⟨x,hx,rfl⟩,List.mem_flatMap.mpr ⟨z,hz,?_⟩⟩
    refine List.mem_map.mpr ⟨x',hx',?_⟩
    grind
  · rintro ⟨h,hnew,hold⟩
    obtain ⟨x,hx,e₁⟩ := List.mem_map.mp hnew
    obtain ⟨z,hz,hzrow⟩ := List.mem_flatMap.mp hold
    obtain ⟨x',hx',e₂⟩ := List.mem_map.mp hzrow
    refine List.mem_flatMap.mpr ⟨z,hz,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨x',hx',?_⟩⟩⟩
    grind

theorem fresh_column_preserves_distinct_shifts {n : Nat} [NeZero n]
    (rows cols : List (Fin n)) (y : Fin n)
    (hrows : rows.Nodup) (old : (allGridShifts rows cols).Nodup)
    (fresh : y ∉ forbiddenColumns rows cols) :
    (allGridShifts rows (y::cols)).Nodup := by
  change (gridColumn rows y ++ allGridShifts rows cols).Nodup
  apply List.nodup_append.mpr
  refine ⟨hrows.map (fun x => y-x) (fun a b neq same => ?_),old,?_⟩
  · apply neq
    grind
  · intro a ha b hb eq
    exact fresh ((forbidden_column_iff rows cols y).mpr ⟨a,ha,eq ▸ hb⟩)

private theorem constant_length_flat {A B : Type} (xs : List A) (f : A → List B) (N : Nat)
    (size : ∀ a, (f a).length=N) : (xs.flatMap f).length=xs.length*N := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,size,ih,Nat.add_mul,Nat.add_comm]

theorem forbidden_columns_size {n : Nat} (rows cols : List (Fin n)) :
    (forbiddenColumns rows cols).length=cols.length * (rows.length*rows.length) := by
  apply constant_length_flat
  intro z
  apply constant_length_flat
  intro x
  simp only [List.length_map]

/-- At most 96p³ of the p⁴ possible ordered column lists are rejected
during insertion into any fixed four distinct rows. Every nonrejected
column keeps the four new cyclic shifts disjoint from all previous ones. -/
theorem four_columns_collision_budget (n : Nat) [NeZero n]
    (rows : List (Fin n)) (size : rows.length=4) :
    forbiddenGridLeaves (List.finRange n)
      (fun pre y => decide (y ∈ forbiddenColumns rows pre)) 4 [] ≤ 96*n^3 := by
  have bound := four_coordinate_exclusions (List.finRange n)
    (fun pre y => decide (y ∈ forbiddenColumns rows pre)) 16 (fun pre => ?_)
  · simpa only [List.length_finRange] using bound
  · have sub : ((List.finRange n).filter (fun y => decide (y ∈ forbiddenColumns rows pre))) ⊆
        forbiddenColumns rows pre := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
    have unique := (List.nodup_finRange n).filter (fun y => decide (y ∈ forbiddenColumns rows pre))
    have h := List.Nodup.length_le_of_subset unique sub
    rwa [forbidden_columns_size,size,show 4*4=16 by decide,Nat.mul_comm pre.length 16] at h

end E138Regularity.Higher
