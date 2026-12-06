import EndpointPlacement

/-! Convert a list of positive undirected edges into a growth board on the same labels. -/

namespace W402.GrowthProgram

def edgeBits : List (Nat × Nat) → Nat
  | [] => 0
  | (u,v) :: rest => edgeBits rest ||| 2^(22*u+v) ||| 2^(22*v+u)

theorem edgeBits_member {n : Nat} {edges : List (Nat × Nat)} (size : n ≤ 21)
    (bounded : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) {x y : Nat} (hy : y < 22)
    (hit : (edgeBits edges).testBit (22*x+y) = true) : (x,y) ∈ edges ∨ (y,x) ∈ edges := by
  induction edges with
  | nil => simp [edgeBits] at hit
  | cons e rest ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨hu,hv⟩ := bounded (u,v) List.mem_cons_self
    have hu' : u < 22 := by omega
    have hv' : v < 22 := by omega
    simp only [edgeBits, Nat.testBit_or, Bool.or_eq_true_iff, Nat.testBit_two_pow,
      decide_eq_true_eq, coordinates hv' hy, coordinates hu' hy] at hit
    rcases hit with (old | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩
    · rcases ih (fun e h => bounded e (List.mem_cons_of_mem _ h)) old with fwd | rev
      · exact Or.inl (List.mem_cons_of_mem _ fwd)
      · exact Or.inr (List.mem_cons_of_mem _ rev)
    · exact Or.inl List.mem_cons_self
    · exact Or.inr List.mem_cons_self

def Placement.ofEdgeList {V : Type u} {edge : V → V → Prop} {a b : V}
    {n : Nat} (edges : List (Nat × Nat)) (name : Nat → V)
    (symm : ∀ u v, edge u v → edge v u)
    (inj : ∀ i j, i < n → j < n → name i = name j → i = j)
    (first : name 0 = a) (second : name 1 = b) (large : 2 ≤ n) (small : n ≤ 21)
    (holds : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ edge (name e.1) (name e.2)) :
    Placement edge a b ⟨n,edgeBits edges⟩ := by
  refine ⟨name,inj,first,second,large,small,?_⟩
  intro u v _ hv h
  rcases edgeBits_member small (fun e he => ⟨(holds e he).1,(holds e he).2.1⟩) hv h with fwd | rev
  · exact holds _ fwd
  · obtain ⟨vv,uu,e⟩ := holds _ rev
    exact ⟨uu,vv,symm _ _ e⟩

end W402.GrowthProgram

#print axioms W402.GrowthProgram.edgeBits_member
#print axioms W402.GrowthProgram.Placement.ofEdgeList
