import SevenEnumerate

namespace E19Seven

def distinctRows : List Nat → List Nat
  | [] => []
  | x::xs => if x∈xs then distinctRows xs else x::distinctRows xs

@[simp] theorem mem_distinctRows {m : Nat} (xs : List Nat) :
    m∈distinctRows xs ↔ m∈xs := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    by_cases h : x∈xs
    · rw [distinctRows,if_pos h,ih]
      simp only [List.mem_cons]
      exact ⟨Or.inr,fun hh => hh.elim (fun e => e ▸ h) id⟩
    · simp [distinctRows,h,ih]

theorem distinctRows_nodup (xs : List Nat) : (distinctRows xs).Nodup := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    by_cases h : x∈xs <;> simp [distinctRows,h,ih]

theorem distinctRows_length (xs : List Nat) : (distinctRows xs).length≤xs.length := by
  induction xs with
  | nil => simp [distinctRows]
  | cons x xs ih =>
    by_cases h : x∈xs
    · simp [distinctRows,h]; omega
    · simpa [distinctRows,h] using ih

def intersectionTypes (points : List Nat) (signature : Nat → Nat) :=
  distinctRows ((points.map signature).filter (fun m => decide (m∈highSites)))

theorem type_mem (points : List Nat) (signature : Nat → Nat) (m : Nat) :
    m∈intersectionTypes points signature ↔
      (∃ p∈points, signature p=m) ∧ m∈highSites := by
  simp [intersectionTypes]

theorem geometric_pair_range {m q : Nat} (small : m<64) (h : q∈pairCells m) :
    q∈List.range 15 := by
  rw [table_cells_geometric ⟨m,small⟩] at h
  exact (List.mem_filter.mp h).1

theorem large_of_pair {m q : Nat} (small : m<64) (h : q∈pairCells m) :
    m∈highSites := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr small,?_⟩
  cases e : pairCells m with
  | nil => rw [e] at h; cases h
  | cons => rfl

/-- A geometric clique of six mutually meeting linear blocks on at most
thirteen points gives one of the enumerated exact covers of the fifteen
unordered pairs, up to the order of their intersection points. -/
theorem six_clique_capture (points : List Nat) (signature : Nat → Nat)
    (card : points.length≤13) (small : ∀ p∈points, signature p<64)
    (meet : ∀ q∈List.range 15, ∃ p∈points, q∈pairCells (signature p))
    (linear : ∀ x∈points, ∀ y∈points, ∀ q, q∈pairCells (signature x) →
      q∈pairCells (signature y) → x=y) :
    ∃ core∈cores, core.Perm (intersectionTypes points signature) := by
  let rows := intersectionTypes points signature
  have room : rows.length≤13 := by
    apply Nat.le_trans (distinctRows_length _)
    exact Nat.le_trans (List.length_filter_le _ _)
      (by simpa using card)
  apply exact_partition_visited highSites pairCells 13 (List.range 15) rows room
  refine ⟨distinctRows_nodup _,?_,?_,?_,?_,?_⟩
  · intro r hr
    exact ((type_mem _ _ _).mp hr).2
  · intro r hr
    have high := ((type_mem _ _ _).mp hr).2
    have nonempty := (List.mem_filter.mp high).2
    cases e : pairCells r with
    | nil => simp [e] at nonempty
    | cons q qs => exact ⟨q,by simp [e]⟩
  · intro r hr q hq
    obtain ⟨⟨p,hp,rfl⟩,_⟩ := (type_mem _ _ _).mp hr
    exact geometric_pair_range (small p hp) hq
  · intro q hq
    obtain ⟨p,hp,hit⟩ := meet q hq
    refine ⟨signature p,(type_mem _ _ _).mpr ⟨⟨p,hp,rfl⟩,large_of_pair (small p hp) hit⟩,hit⟩
  · intro a ha b hb q qa qb
    obtain ⟨⟨x,hx,rfl⟩,_⟩ := (type_mem _ _ _).mp ha
    obtain ⟨⟨y,hy,rfl⟩,_⟩ := (type_mem _ _ _).mp hb
    exact congrArg signature (linear x hx y hy q qa qb)

end E19Seven
#print axioms E19Seven.six_clique_capture
