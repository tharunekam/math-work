import HalfDisjunction

/-! Machine-readable two-literal clauses guarded by the twenty-one-red cardinality case. -/

namespace Green17Tight139

def starts : List Nat := [0,17,34,102,119,136]
def positions : List Nat := starts.flatMap fun b => (List.range 3).map (b+·)
def borderPairs : List (Nat × Nat) := positions.flatMap fun a => positions.map fun b => (a,139+b)

theorem count_positions : positions.length=18 := by decide +kernel
theorem positions_distinct : positions.Nodup := by decide +kernel
theorem count_pairs : borderPairs.length=324 := by decide +kernel
theorem pairs_distinct : borderPairs.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply positions_distinct.imp
    intro x y ne eq
    exact ne (Nat.add_left_cancel (congrArg Prod.snd eq))
  · apply positions_distinct.imp
    intro a b ne x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

private theorem decompose {x : Nat} (within : x∈positions) :
    ∃ b j, Borders b ∧ j<3 ∧ x=b+j := by
  obtain ⟨b,hb,inside⟩ := List.mem_flatMap.mp within
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp inside
  exact ⟨b,j,by simpa [Borders,starts] using hb,List.mem_range.mp hj,eq.symm⟩

theorem all_pair_clauses (f : Nat → Bool) (m : Original278 f) (small : Green17Prefix204.count f 0 278≤21)
    (pair : Nat × Nat) (member : pair∈borderPairs) : ¬(f pair.1=true ∧ f pair.2=true) := by
  obtain ⟨a,ha,inner⟩ := List.mem_flatMap.mp member
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp inner
  obtain ⟨u,i,hu,hi,rfl⟩ := decompose ha
  obtain ⟨v,j,hv,hj,rfl⟩ := decompose hb
  exact fun red => cross_red_excluded f m small u v i j hu hv hi hj red.1 red.2

#print axioms all_pair_clauses
#print axioms pairs_distinct
end Green17Tight139
