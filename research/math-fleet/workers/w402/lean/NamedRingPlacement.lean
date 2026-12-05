import MarkedRing

namespace W402

open SimpleGraph

/-- Inverse of the naming convention used by a marked ring. -/
def ringNamePosition (arc label : ℕ) : ℕ :=
  if label = 0 then 0 else if label = 1 then arc
  else if label ≤ arc then label-1 else label

theorem position_name_ring (arc j : ℕ) (nontrivial : 2 ≤ arc) :
    ringNamePosition arc (ringPositionName arc j) = j := by
  by_cases zero : j = 0
  · subst j
    simp [ringPositionName, ringNamePosition]
  by_cases endpoint : j = arc
  · subst j
    simp [ringPositionName, ringNamePosition, show arc ≠ 0 by omega]
  by_cases inside : j < arc
  · have before : j + 1 ≤ arc := by omega
    have shifted : j + 1 ≠ 1 := by omega
    simp [ringPositionName, ringNamePosition, zero, endpoint, inside, before, shifted]
  · have later : ¬ j ≤ arc := by omega
    have nonunit : j ≠ 1 := by omega
    simp [ringPositionName, ringNamePosition, zero, endpoint, inside, later, nonunit]

theorem name_position_ring (arc j : ℕ) (nontrivial : 2 ≤ arc) :
    ringPositionName arc (ringNamePosition arc j) = j := by
  unfold ringPositionName ringNamePosition
  split_ifs <;> omega

theorem ring_position_lt {arc j n : ℕ} (ha : arc < n) (hj : j < n) :
    ringNamePosition arc j < n := by
  unfold ringNamePosition
  split_ifs <;> omega

theorem ring_name_lt {arc j n : ℕ} (ha : 2 ≤ arc) (inside : arc < n) (hj : j < n) :
    ringPositionName arc j < n := by
  unfold ringPositionName
  split_ifs <;> omega

/-- A cyclic list of vertices with marks at positions zero and arc gives
exactly the named positive-edge placement used by the search. -/
theorem named_ring_placement {V : Type*} {G : SimpleGraph V} {a b : V} {n arc : ℕ}
    (allowed : admissibleRing n arc) (f : ℕ → V)
    (inject : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (left : f 0 = a) (right : f arc = b)
    (next : ∀ i < n, G.Adj (f i) (f ((i+1)%n))) : RingSeed G a b n arc := by
  have lo := allowed.1
  have twice := allowed.2.1
  have inside : arc < n := by omega
  let label : Fin n → V := fun i => f (ringNamePosition arc i.val)
  let xs := List.ofFn label
  have size : xs.length = n := by simp [xs]
  have atName (i : ℕ) (hi : i < n) : name xs a i = f (ringNamePosition arc i) := by
    have room : i < xs.length := by omega
    rw [name_at xs a room]
    simp only [xs,List.getElem_ofFn,label]
  refine ⟨allowed,xs,size,?_,?_,?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < n := size ▸ i.isLt
    have hj : j.val < n := size ▸ j.isLt
    have images : f (ringNamePosition arc i.val) = f (ringNamePosition arc j.val) := by
      simpa only [xs,List.getElem_ofFn,label] using eq
    have same := inject _ (ring_position_lt inside hi) _ (ring_position_lt inside hj) images
    have names := congrArg (ringPositionName arc) same
    rw [name_position_ring _ _ lo,name_position_ring _ _ lo] at names
    exact Fin.ext names
  · apply List.ext_getElem
    · simp [size]
      omega
    · intro i h₁ h₂
      have less : i < 2 := by simpa using h₂
      have both : i = 0 ∨ i = 1 := by omega
      rcases both with rfl | rfl <;> simp [xs,label,ringNamePosition,left,right]
  · intro e he
    obtain ⟨j,range,eq⟩ := List.mem_map.mp he
    have hj := List.mem_range.mp range
    subst e
    have modulo := Nat.mod_lt (j+1) (show 0 < n by omega)
    have bound := ring_name_lt lo inside hj
    have bound' := ring_name_lt lo inside modulo
    refine ⟨bound,bound',?_⟩
    change G.Adj (name xs a (ringPositionName arc j))
      (name xs a (ringPositionName arc ((j+1)%n)))
    rw [atName _ bound,atName _ bound',position_name_ring _ _ lo,position_name_ring _ _ lo]
    exact next j hj

/-- Cyclic succession on distinct names is a subgraph copy of the cycle graph. -/
theorem cycle_of_successors {V : Type*} {G : SimpleGraph V} {n : ℕ} (large : 3 ≤ n)
    (f : ℕ → V) (inject : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (next : ∀ i < n, G.Adj (f i) (f ((i+1)%n))) : cycleGraph n ⊑ G := by
  let : NeZero n := ⟨by omega⟩
  have one : 1 < n := by omega
  have adjacent (i : Fin n) : G.Adj (f i.val) (f (i+1 : Fin n).val) := by
    simpa only [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt one] using next i.val i.isLt
  refine ⟨⟨⟨fun i => f i.val,?_⟩,fun i j eq => Fin.ext (inject _ i.isLt _ j.isLt eq)⟩⟩
  intro i j adj
  have diff : i-j = 1 ∨ j-i = 1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt one] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i = j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (adjacent j).symm
  · have eq : j = i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using adjacent i

theorem dyadic_or_named_ring {V : Type*} {G : SimpleGraph V} {a b : V} {n arc : ℕ}
    (lower : 2 ≤ arc) (orient : 2*arc ≤ n) (cap : n ≤ 21) (f : ℕ → V)
    (inject : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (left : f 0 = a) (right : f arc = b)
    (next : ∀ i < n, G.Adj (f i) (f ((i+1)%n))) : Dyadic G ∨ RingSeed G a b n arc := by
  have cycle := cycle_of_successors (by omega : 3 ≤ n) f inject next
  by_cases four : n = 4
  · subst n
    exact Or.inl ⟨2,by decide,cycle⟩
  by_cases eight : n = 8
  · subst n
    exact Or.inl ⟨3,by decide,cycle⟩
  by_cases sixteen : n = 16
  · subst n
    exact Or.inl ⟨4,by decide,cycle⟩
  exact Or.inr (named_ring_placement ⟨lower,orient,cap,four,eight,sixteen⟩ f inject left right next)

end W402
