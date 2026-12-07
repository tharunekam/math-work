import BallModel

/-! Transfer an actual symmetric ten-slot adjacency table to the twenty-one
Boolean variables used by both rooted-ball refutations. -/
namespace W402.BallLabels
open W402.BallModel

def pairs : List (Nat × Nat) :=
  [(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),
   (4,5),(4,6),(4,7),(4,8),(4,9),
   (5,6),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8),(7,9),(8,9)]

def forId (i : Nat) : Nat × Nat := pairs[i-1]?.getD (0,0)

theorem pair_identity : ∀ x y : Fin 10, 3 ≤ x.val → 3 ≤ y.val → x.val ≠ y.val →
    forId (edgeId x.val y.val) = (min x.val y.val,max x.val y.val) := by decide +kernel

def readValue (edge : Nat → Nat → Bool) (i : Nat) : Bool :=
  edge (forId i).1 (forId i).2

theorem read_internal (edge : Nat → Nat → Bool) (symm : ∀ x y, edge x y = edge y x)
    {x y : Nat} (lx : 3 ≤ x) (ly : 3 ≤ y) (hx : x < 10) (hy : y < 10) (diff : x ≠ y) :
    readValue edge (edgeId x y) = edge x y := by
  have decoded := pair_identity ⟨x,hx⟩ ⟨y,hy⟩ lx ly diff
  change forId (edgeId x y) = (min x y,max x y) at decoded
  simp only [readValue,decoded]
  by_cases order : x ≤ y
  · rw [Nat.min_eq_left order,Nat.max_eq_right order]
  · have reverse : y ≤ x := by omega
    simpa only [Nat.min_eq_right reverse,Nat.max_eq_left reverse] using symm y x

structure Table (triangle : Bool) (edge : Nat → Nat → Bool) : Prop where
  symm : ∀ x y, edge x y = edge y x
  rooted : ∀ x y, x < 10 → y < 10 → x ≠ y → ¬ 3 ≤ min x y →
    edge x y = stem triangle (x,y)
  front : ∀ x ∈ frontier triangle, ∀ omitted,
    ∃ y ∈ candidates x [omitted], edge x y = true
  outer : ∀ x ∈ slots, x ∉ frontier triangle → ∀ f ∈ frontier triangle, edge x f = true →
    ∀ omitted, ∃ y ∈ candidates x [f,omitted], edge x y = true
  missing : ∀ vs : List Nat, (vs.length = 4 ∨ vs.length = 8) → vs.Nodup →
    (∀ x ∈ vs, x < 10) → ∃ p ∈ ringEdges vs,
      p.1 < 10 ∧ p.2 < 10 ∧ p.1 ≠ p.2 ∧ edge p.1 p.2 = false

theorem slot_bounds {n : Nat} (member : n ∈ slots) : 3 ≤ n ∧ n < 10 := by
  simp [slots] at member
  omega

theorem front_bounds {triangle : Bool} {n : Nat} (member : n ∈ frontier triangle) :
    3 ≤ n ∧ n < 10 := by
  cases triangle <;> simp [frontier] at member <;> omega

theorem candidate_bounds {x y : Nat} {omitList : List Nat} (member : y ∈ candidates x omitList) :
    3 ≤ y ∧ y < 10 ∧ x ≠ y := by
  obtain ⟨slot, cond⟩ := List.mem_filter.mp member
  have hy := slot_bounds slot
  exact ⟨hy.1,hy.2,(of_decide_eq_true cond).1.symm⟩

theorem Table.to_model {triangle : Bool} {edge : Nat → Nat → Bool} (table : Table triangle edge) :
    LocalModel triangle (readValue edge) := by
  constructor
  · intro x hx omitted
    obtain ⟨y,hy,yes⟩ := table.front x hx omitted
    have xb := front_bounds hx
    obtain ⟨low,high,diff⟩ := candidate_bounds hy
    exact ⟨y,hy,(read_internal edge table.symm xb.1 low xb.2 high diff).trans yes⟩
  · intro x hx notFront f hf connects omitted
    have xb := slot_bounds hx
    have fb := front_bounds hf
    have diff : x ≠ f := by
      rintro rfl
      exact notFront hf
    have link := (read_internal edge table.symm xb.1 fb.1 xb.2 fb.2 diff).symm.trans connects
    obtain ⟨y,hy,yes⟩ := table.outer x hx notFront f hf link omitted
    obtain ⟨low,high,ne⟩ := candidate_bounds hy
    exact ⟨y,hy,(read_internal edge table.symm xb.1 low xb.2 high ne).trans yes⟩
  · intro vs size nodup bounds
    obtain ⟨p,member,hx,hy,diff,absent⟩ := table.missing vs size nodup bounds
    refine ⟨p,member,?_⟩
    by_cases both : 3 ≤ min p.1 p.2
    · have lowX : 3 ≤ p.1 := Nat.le_trans both (Nat.min_le_left _ _)
      have lowY : 3 ≤ p.2 := Nat.le_trans both (Nat.min_le_right _ _)
      simpa only [edgeAt,internal,decide_eq_true both,if_true] using
        (read_internal edge table.symm lowX lowY hx hy diff).trans absent
    · have fixed := table.rooted p.1 p.2 hx hy diff both
      simpa only [edgeAt,internal,decide_eq_false both,Bool.false_eq_true,if_false] using
        fixed.symm.trans absent

end W402.BallLabels
#print axioms W402.BallLabels.pair_identity
#print axioms W402.BallLabels.read_internal
#print axioms W402.BallLabels.Table.to_model
